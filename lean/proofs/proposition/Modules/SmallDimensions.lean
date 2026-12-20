import Mathlib

open scoped Quaternion BigOperators
namespace QuaternionMUB

abbrev H := Quaternion ℝ

def qI : H := ⟨0,1,0,0⟩
def qJ : H := ⟨0,0,1,0⟩
def qK : H := ⟨0,0,0,1⟩

def inner {d : ℕ} (u v : Fin d → H) : H :=
  ∑ r,star (u r)*v r

def modulusSq (q : H) : ℝ := q.re^2+q.imI^2+q.imJ^2+q.imK^2

abbrev CompleteFamily (d : ℕ) :=
  ∃ bases : Fin (2*d+1) → Fin d → Fin d → H,
    Function.Injective bases ∧
      (∀ b i j,inner (bases b i) (bases b j) = if i=j then 1 else 0) ∧
      ∀ b c, b≠c → ∀ i j,modulusSq (inner (bases b i) (bases c j))=1/(d:ℝ)


end QuaternionMUB
