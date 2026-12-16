/* OPAC-038 lecture. VOD with a separate, byte-for-byte original MP4 download. */
(() => {
  'use strict';
  const video = document.getElementById('lecture-video');
  const save = document.getElementById('download-iris');
  if (!video || !save) return;
  const dir = new URL('media/', document.baseURI);
  const manifest = new URL('iris.m3u8', dir);
  const size = 79039015, chunk = 7680000;
  const checksum = '2475e929f16b62765f09db1c795b97818c064a9e5ba9a49c15439e614e25a4de';
  const amount = save.querySelector('span');
  const status = document.createElement('p');
  status.className = 'lc-file-status';
  status.style.cssText = 'font-size:14px;color:var(--lc-quiet);margin:-8px 0 16px';
  status.setAttribute('role','status');
  status.hidden = true;
  save.parentElement.after(status);
  function notify(text) {
    status.hidden = !text;
    status.textContent = text;
  }

  async function read(file, bytes) {
    const path = new URL(file, dir);
    if (!path.href.startsWith(dir.href)) throw new Error('Invalid media path');
    for (let n=0; n<3; n++) {
      const request = new AbortController();
      const timer = setTimeout(() => request.abort(), 45000);
      try {
        const res = await fetch(path, {signal:request.signal, cache:n ? 'reload':'default'});
        if (!res.ok) throw new Error('Missing media');
        const data = await res.arrayBuffer();
        if (bytes && data.byteLength !== bytes) throw new Error('Incomplete media');
        return data;
      } catch (err) {
        if (n === 2) throw err;
      } finally {
        clearTimeout(timer);
      }
    }
  }

  // The archive is loaded only when the visitor requests it.
  let master, ready = false;
  async function assemble() {
    save.setAttribute('aria-busy','true');
    notify('Preparing the original 1080p MP4. Keep this page open.');
    amount.textContent = '0%';
    const data = new Uint8Array(size);
    let loaded = 0, next = 0;
    async function worker() {
      while (next * chunk < size) {
        const index = next++, pos = index * chunk;
        const count = Math.min(chunk, size - pos);
        const part = await read('iris-' + String(index).padStart(2, '0') + '.bin', count);
        data.set(new Uint8Array(part), pos);
        loaded += count;
        amount.textContent = Math.floor(100 * loaded / size) + '%';
      }
    }
    await Promise.allSettled([worker(),worker(),worker()]);
    if (loaded !== size) throw new Error('Incomplete file');
    if (window.crypto?.subtle) {
      amount.textContent = 'Checking';
      const digest = new Uint8Array(await crypto.subtle.digest('SHA-256', data));
      const hex = Array.from(digest, b => b.toString(16).padStart(2,'0')).join('');
      if (hex !== checksum) throw new Error('Checksum mismatch');
    }
    return URL.createObjectURL(new Blob([data], {type:'video/mp4'}));
  }
  function original() {
    if (!master) master = assemble().then(url => {
      save.href = url;
      save.download = 'OPAC-038-Iris.mp4';
      ready = true;
      notify('The MP4 is ready. If it didn’t save, select Download MP4 again.');
      return url;
    }).catch(err => {
      master = null;
      notify('The MP4 could not be prepared. Check your connection and try again.');
      throw err;
    }).finally(() => {
      save.removeAttribute('aria-busy');
      amount.textContent = '79 MB';
    });
    return master;
  }
  save.addEventListener('click', async e => {
    if (ready) return;
    e.preventDefault();
    if (save.hasAttribute('aria-busy')) return;
    try { await original(); save.click(); } catch {}
  });

  let fallback = false;
  function offerOriginal() {
    if (fallback) return;
    fallback = true;
    const bar = document.createElement('p');
    bar.className = 'lc-stream-status';
    bar.style.cssText = 'font-size:14px;color:var(--lc-quiet);margin-bottom:12px';
    bar.setAttribute('role','alert');
    const button = document.createElement('button');
    button.type = 'button';
    button.textContent = 'Play the original MP4 (79 MB)';
    button.style.textDecoration = 'underline';
    bar.append('Streaming is unavailable. ', button);
    video.before(bar);
    button.addEventListener('click', async () => {
      button.disabled = true;
      button.textContent = 'Loading the MP4…';
      try {
        const url = await original();
        notify('');
        const position = video.currentTime;
        video.src = url;
        if (position) video.currentTime = position;
        bar.remove();
        video.play().catch(() => notify('Press play to start the MP4.'));
      } catch {
        button.disabled = false;
        button.textContent = 'Try the MP4 again';
      }
    });
  }
  video.addEventListener('error', offerOriginal, {once:true});

  // Safari has native HLS. Elsewhere append this VOD's multiplexed fMP4
  // fragments in their original timestamp space, including non-linear seeks.
  const mime = 'video/mp4; codecs="avc1.640032,mp4a.40.2"';
  const mse = window.MediaSource?.isTypeSupported(mime);
  if (video.canPlayType('application/vnd.apple.mpegurl') && (!mse || /Apple/.test(navigator.vendor))) {
    video.src = manifest.href;
    return;
  }
  if (!mse) return offerOriginal();
  const source = new MediaSource();
  video.preload = 'metadata';
  video.src = URL.createObjectURL(source);
  source.addEventListener('sourceopen', async () => {
    URL.revokeObjectURL(video.src);
    try {
      const playlist = new TextDecoder().decode(await read(manifest));
      const init = playlist.match(/#EXT-X-MAP:URI="([^"]+)"/)?.[1];
      const parts = [];
      let duration = 0;
      for (const entry of playlist.matchAll(/#EXTINF:([\d.]+),[^\n]*\n([^\r\n]+)/g)) {
        duration += Number(entry[1]);
        parts.push({file:entry[2],end:duration});
      }
      if (!init || !parts.length || !playlist.includes('#EXT-X-ENDLIST')) throw new Error('Invalid playlist');
      const buf = source.addSourceBuffer(mime);
      source.duration = duration;
      buf.addEventListener('error', offerOriginal);
      function append(bytes) {
        return new Promise(resolve => {
          buf.addEventListener('updateend', resolve, {once:true});
          buf.appendBuffer(bytes);
        });
      }
      await append(await read(init));
      let busy = false;
      // Look in the real buffer so that memory pressure can evict old segments.
      function buffered(i) {
        const mid = ((parts[i-1]?.end || 0) + parts[i].end) / 2;
        const ranges = buf.buffered;
        for (let j=0; j<ranges.length; j++) {
          if (ranges.start(j) <= mid && ranges.end(j) >= mid) return true;
        }
        return false;
      }
      async function fill() {
        if (busy || fallback) return;
        busy = true;
        try {
          while (!fallback && source.readyState !== 'closed') {
            const t = video.currentTime;
            const start = parts.findIndex(p => p.end > t - 0.4);
            if (start === -1) return;
            let i = start;
            while (i < parts.length && buffered(i)) {
              if (parts[i].end > t + 15) return;
              i++;
            }
            if (i === parts.length) {
              if (source.readyState === 'open') source.endOfStream();
              return;
            }
            await append(await read(parts[i].file));
          }
        } catch {
          offerOriginal();
        } finally { busy = false; }
      }
      for (const event of ['loadedmetadata','play','timeupdate','seeking','waiting']) {
        video.addEventListener(event, fill);
      }
      fill();
    } catch {
      offerOriginal();
    }
  }, {once:true});
})();

