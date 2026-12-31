import CrankSeriesAlgebra
namespace OPAC.Crank.JZ

def boundary (m : Nat) (n : Int) : Int :=
  let t := n-m
  let r : Int := m+1
  P (m+1) t - P (m+1) (t-1) - P (m+1) (t-r) +
    P (m+1) (t-r-2) + P (m+1) (t-r-3) - P (m+1) (t-2*r-5)

def delay (k m : Nat) : Int := energy k m + 4 + m + 3*k
def bonus (k m : Nat) (n : Int) : Int :=
  let t := n-delay k m
  let b := k+m+1
  PP (k+1) b t - PP (k+1) b (t-m+1) +
    PP (k+1) b (t-m-k) - PP (k+1) b (t-m-k-3)
end OPAC.Crank.JZ
