import DissectCompTheta
/-! Exact parity routing for the exceptional slots and their targets. -/
namespace OPAC.Core.Charges.Comp
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000

theorem pattern11111 {n : Nat} (h : n%5=4) (j : Int) (x : Five) (g : x.sum=1)
    (w : sig x=⟨1,1,1,1,1⟩) : theta n j x=tau5 j (deg n x) := by
  apply transfer h j g (y:=five) (by decide) (by decide) (fun s => ⟨s.a,s.b,s.c,s.d,s.e⟩)
  · intro s;rfl
  · intro s;simp only [Five.energy,Five.sq,Five.sum] <;> omega
  · intro s
    rw [bgEq,bgEq,w,show sig five=⟨1,1,1,1,1⟩ by decide]

theorem pattern00100 {n : Nat} (h : n%5=4) (j : Int) (x : Five) (g : x.sum=1)
    (w : sig x=⟨-1,-1,1,-1,-1⟩) : theta n j x=tau1 j (deg n x) := by
  apply transfer h j g (y:=one) (by decide) (by decide) (fun s => ⟨s.a,s.b,s.c,s.d,s.e⟩)
  · intro s;rfl
  · intro s;simp only [Five.energy,Five.sq,Five.sum] <;> omega
  · intro s
    rw [bgEq,bgEq,w,show sig one=⟨-1,-1,1,-1,-1⟩ by decide]

theorem pattern01101 {n : Nat} (h : n%5=4) (j : Int) (x : Five) (g : x.sum=1)
    (w : sig x=⟨-1,1,1,-1,1⟩) : theta n j x=tau3 j (deg n x) := by
  apply transfer h j g (y:=three) (by decide) (by decide) (fun s => ⟨s.a,s.b,s.c,s.d,s.e⟩)
  · intro s;rfl
  · intro s;simp only [Five.energy,Five.sq,Five.sum] <;> omega
  · intro s
    rw [bgEq,bgEq,w,show sig three=⟨-1,1,1,-1,1⟩ by decide]

theorem pattern10101 {n : Nat} (h : n%5=4) (j : Int) (x : Five) (g : x.sum=1)
    (w : sig x=⟨1,-1,1,-1,1⟩) : theta n j x=tau3 j (deg n x) := by
  apply transfer h j g (y:=three) (by decide) (by decide) (fun s => ⟨s.b,s.a,s.c,s.d,s.e⟩)
  · intro s;rfl
  · intro s;simp only [Five.energy,Five.sq,Five.sum] <;> omega
  · intro s
    rw [bgEq,bgEq,w,show sig three=⟨-1,1,1,-1,1⟩ by decide]
    simp only [mix,Five.sum] <;> omega

theorem pattern10110 {n : Nat} (h : n%5=4) (j : Int) (x : Five) (g : x.sum=1)
    (w : sig x=⟨1,-1,1,1,-1⟩) : theta n j x=tau3 j (deg n x) := by
  apply transfer h j g (y:=three) (by decide) (by decide) (fun s => ⟨s.b,s.a,s.c,s.e,s.d⟩)
  · intro s;rfl
  · intro s;simp only [Five.energy,Five.sq,Five.sum] <;> omega
  · intro s
    rw [bgEq,bgEq,w,show sig three=⟨-1,1,1,-1,1⟩ by decide]
    simp only [mix,Five.sum] <;> omega

theorem pattern00111 {n : Nat} (h : n%5=4) (j : Int) (x : Five) (g : x.sum=1)
    (w : sig x=⟨-1,-1,1,1,1⟩) : theta n j x=tau3 j (deg n x) := by
  apply transfer h j g (y:=three) (by decide) (by decide) (fun s => ⟨s.a,s.d,s.c,s.b,s.e⟩)
  · intro s;rfl
  · intro s;simp only [Five.energy,Five.sq,Five.sum] <;> omega
  · intro s
    rw [bgEq,bgEq,w,show sig three=⟨-1,1,1,-1,1⟩ by decide]
    simp only [mix,Five.sum] <;> omega

theorem pattern11100 {n : Nat} (h : n%5=4) (j : Int) (x : Five) (g : x.sum=1)
    (w : sig x=⟨1,1,1,-1,-1⟩) : theta n j x=tau3 j (deg n x) := by
  apply transfer h j g (y:=three) (by decide) (by decide) (fun s => ⟨s.e,s.b,s.c,s.d,s.a⟩)
  · intro s;rfl
  · intro s;simp only [Five.energy,Five.sq,Five.sum] <;> omega
  · intro s
    rw [bgEq,bgEq,w,show sig three=⟨-1,1,1,-1,1⟩ by decide]
    simp only [mix,Five.sum] <;> omega

theorem pattern01110 {n : Nat} (h : n%5=4) (j : Int) (x : Five) (g : x.sum=1)
    (w : sig x=⟨-1,1,1,1,-1⟩) : theta n j x=tau3 j (deg n x) := by
  apply transfer h j g (y:=three) (by decide) (by decide) (fun s => ⟨s.a,s.b,s.c,s.e,s.d⟩)
  · intro s;rfl
  · intro s;simp only [Five.energy,Five.sq,Five.sum] <;> omega
  · intro s
    rw [bgEq,bgEq,w,show sig three=⟨-1,1,1,-1,1⟩ by decide]
    simp only [mix,Five.sum] <;> omega


theorem badOdd {n : Nat} (h : n%5=4) (j : Int) (x : Five) (g : x.sum=1) (b : Bad x)
    (p : x.b%2=1) : kernel n j (x)=A j (deg n (x)) := by
  have a : (x).sum=1 := by exact g
  have e : (x).e=1 := b.1
  unfold Bad at b
  rw [kernel,pattern11111 h j _ a,pattern10101 h j _ ((x).pair a).1,degT _ a,e]
  · rfl
  all_goals
    simp only [sig,Five.charge,Five.mk.injEq]
    try simp only [Five.T]
    unfold sign
    (repeat' apply And.intro) <;> (repeat' split) <;> omega

theorem badEven {n : Nat} (h : n%5=4) (j : Int) (x : Five) (g : x.sum=1) (b : Bad x)
    (p : x.b%2=0) : kernel n j (x)=Ap j (deg n (x)) := by
  have a : (x).sum=1 := by exact g
  have e : (x).e=1 := b.1
  unfold Bad at b
  rw [kernel,pattern10101 h j _ a,pattern11111 h j _ ((x).pair a).1,degT _ a,e]
  · rfl
  all_goals
    simp only [sig,Five.charge,Five.mk.injEq]
    try simp only [Five.T]
    unfold sign
    (repeat' apply And.intro) <;> (repeat' split) <;> omega

theorem vOdd {n : Nat} (h : n%5=4) (j : Int) (x : Five) (g : x.sum=1) (b : Bad x)
    (p : x.b%2=1) : kernel n j (V x)=B j (deg n (V x)) := by
  have a : (V x).sum=1 := by simp only [Five.sum,V] at g ⊢;omega
  have e : (V x).e=1 := by have z := b.1;simp only [z,V] <;> omega
  unfold Bad at b
  rw [kernel,pattern01110 h j _ a,pattern00100 h j _ ((V x).pair a).1,degT _ a,e]
  · rfl
  all_goals
    simp only [sig,Five.charge,Five.mk.injEq,V]
    try simp only [Five.T]
    unfold sign
    (repeat' apply And.intro) <;> (repeat' split) <;> omega

theorem vEven {n : Nat} (h : n%5=4) (j : Int) (x : Five) (g : x.sum=1) (b : Bad x)
    (p : x.b%2=0) : kernel n j (V x)=C j (deg n (V x)) := by
  have a : (V x).sum=1 := by simp only [Five.sum,V] at g ⊢;omega
  have e : (V x).e=1 := by have z := b.1;simp only [z,V] <;> omega
  unfold Bad at b
  rw [kernel,pattern00100 h j _ a,pattern01110 h j _ ((V x).pair a).1,degT _ a,e]
  · rfl
  all_goals
    simp only [sig,Five.charge,Five.mk.injEq,V]
    try simp only [Five.T]
    unfold sign
    (repeat' apply And.intro) <;> (repeat' split) <;> omega

theorem w0Odd {n : Nat} (h : n%5=4) (j : Int) (x : Five) (g : x.sum=1) (b : Bad x)
    (p : x.b%2=1) : kernel n j (W0 x)=E j (deg n (W0 x)) := by
  have a : (W0 x).sum=1 := by simp only [Five.sum,W0] at g ⊢;omega
  have e : (W0 x).e=2 := by have z := b.1;simp only [z,W0] <;> omega
  unfold Bad at b
  rw [kernel,pattern00111 h j _ a,pattern00111 h j _ ((W0 x).pair a).1,degT _ a,e]
  · rfl
  all_goals
    simp only [sig,Five.charge,Five.mk.injEq,W0]
    try simp only [Five.T]
    unfold sign
    (repeat' apply And.intro) <;> (repeat' split) <;> omega

theorem w1Odd {n : Nat} (h : n%5=4) (j : Int) (x : Five) (g : x.sum=1) (b : Bad x)
    (p : x.b%2=1) : kernel n j (W1 x)=E j (deg n (W1 x)) := by
  have a : (W1 x).sum=1 := by simp only [Five.sum,W1] at g ⊢;omega
  have e : (W1 x).e=2 := by have z := b.1;simp only [z,W1] <;> omega
  unfold Bad at b
  rw [kernel,pattern11100 h j _ a,pattern11100 h j _ ((W1 x).pair a).1,degT _ a,e]
  · rfl
  all_goals
    simp only [sig,Five.charge,Five.mk.injEq,W1]
    try simp only [Five.T]
    unfold sign
    (repeat' apply And.intro) <;> (repeat' split) <;> omega

theorem w0Even {n : Nat} (h : n%5=4) (j : Int) (x : Five) (g : x.sum=1) (b : Bad x)
    (p : x.b%2=0) : kernel n j (W0 x)=E j (deg n (W0 x)) := by
  have a : (W0 x).sum=1 := by simp only [Five.sum,W0] at g ⊢;omega
  have e : (W0 x).e=2 := by have z := b.1;simp only [z,W0] <;> omega
  unfold Bad at b
  rw [kernel,pattern01101 h j _ a,pattern01101 h j _ ((W0 x).pair a).1,degT _ a,e]
  · rfl
  all_goals
    simp only [sig,Five.charge,Five.mk.injEq,W0]
    try simp only [Five.T]
    unfold sign
    (repeat' apply And.intro) <;> (repeat' split) <;> omega

theorem w1Even {n : Nat} (h : n%5=4) (j : Int) (x : Five) (g : x.sum=1) (b : Bad x)
    (p : x.b%2=0) : kernel n j (W1 x)=E j (deg n (W1 x)) := by
  have a : (W1 x).sum=1 := by simp only [Five.sum,W1] at g ⊢;omega
  have e : (W1 x).e=2 := by have z := b.1;simp only [z,W1] <;> omega
  unfold Bad at b
  rw [kernel,pattern10110 h j _ a,pattern10110 h j _ ((W1 x).pair a).1,degT _ a,e]
  · rfl
  all_goals
    simp only [sig,Five.charge,Five.mk.injEq,W1]
    try simp only [Five.T]
    unfold sign
    (repeat' apply And.intro) <;> (repeat' split) <;> omega

theorem threeEq {n : Nat} (h : n%5=4) (j : Int) :
    kernel n j three=E j (deg n three) := by
  rw [kernel,pattern01101 h j _ (by decide) (by decide),
    pattern01101 h j _ (by decide) (by decide),degT _ (by decide)]
  rfl
#print axioms badEven
#print axioms threeEq
