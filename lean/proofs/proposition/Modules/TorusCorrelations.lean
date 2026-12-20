import TorusEquivalence

open scoped Quaternion ComplexConjugate

namespace QuaternionMUB

theorem relative_plane_parts (a b c d e f g h : ℝ) :
    let p := jPlane a b * iPlane c d
    let q := jPlane e f * iPlane g h
    let left : ℂ := ⟨c,d⟩
    let right : ℂ := ⟨g,h⟩
    (complexPart (star p*q) = (a*e+b*f) • (conj left * right)) ∧
    (perpendicularPart (star p*q) = (a*f-b*e) • (conj left * conj right)) := by
  dsimp only
  constructor <;> apply Complex.ext <;>
    simp [jPlane,iPlane,complexPart,perpendicularPart,Complex.mul_re,Complex.mul_im] <;> ring


end QuaternionMUB
