import AxisAgreement

open scoped Quaternion ComplexConjugate BigOperators
namespace QuaternionMUB

lemma mul_re_comm (x y : H) : (x*y).re = (y*x).re := by
  simp only [Quaternion.re_mul]
  ring

lemma mul_re_rotate (x y z : H) : (x*y*z).re = (y*(z*x)).re := by
  rw [mul_assoc, mul_re_comm x, mul_assoc]

lemma complex_dot_parts (a b c d : ℂ) :
    (fromParts a b * star (fromParts c d)).re =
      (a * conj c + b * conj d).re := by
  simp [fromParts, Complex.mul_re]
  ring

lemma edge_inner_re (p r q s : H) (a b : ℂ) :
    (star (p * fromParts a 0 * star r) * (q * fromParts b 0 * star s)).re =
      (conj a * b * (complexPart (star p * q) * conj (complexPart (star r * s))) +
        conj a * conj b * (perpendicularPart (star p * q) *
          conj (perpendicularPart (star r * s)))).re := by
  have ha : star (fromParts a 0) = fromParts (conj a) 0 := by
    apply QuaternionAlgebra.ext <;> simp [fromParts]
  rw [star_mul, star_mul, star_star, ha]
  have h :
      ((r * (fromParts (conj a) 0 * star p)) * (q * fromParts b 0 * star s)).re =
      ((fromParts (conj a) 0 * (star p * q) * fromParts b 0) * (star s * r)).re := by
    rw [mul_assoc r, mul_re_comm r]
    congr 1
    simp only [mul_assoc]
  have hstar : star s * r = star (star r * s) := by simp
  rw [h, hstar]
  conv_lhs =>
    arg 1
    arg 1
    arg 1
    arg 2
    rw [← parts_reconstruct (star p * q)]
  rw [sandwich_parts]
  conv_lhs =>
    arg 1
    arg 2
    arg 1
    rw [← parts_reconstruct (star r * s)]
  rw [complex_dot_parts]
  congr 1
  ring

def edgeVector (phase : Fin 3 → H) (a : ℂ) (i : Fin 3) : H :=
  phase i * fromParts a 0 * star (phase (i+1))

def realDot (u v : Fin 3 → H) : ℝ :=
  ∑ i, (star (u i) * v i).re

lemma correlation_eq_sum (z : Fin 3 → ℂ) :
    (∑ i, z i * conj (z (i+1))) = correlation (z 0) (z 1) (z 2) := by
  rw [Fin.sum_univ_three]
  change z 0 * conj (z 1) + z 1 * conj (z 2) + z 2 * conj (z 0) = _
  unfold correlation
  ring

theorem edge_spaces_orthogonal (p q : Fin 3 → H) (a b : ℂ)
    (hflat : ∃ k : ℝ, ∀ s t, modulusSq
      (quaternionOverlap (fun r => star (p r) * q r) s t) = k) :
    realDot (edgeVector p a) (edgeVector q b) = 0 := by
  let z := fun r => star (p r) * q r
  let x := complexPart ∘ z
  let y := perpendicularPart ∘ z
  have hz : (fun r => fromParts (x r) (y r)) = z := by
    funext r
    exact parts_reconstruct (z r)
  obtain ⟨hx, hy⟩ := (flat_quaternion_fourier x y).mp (by rwa [hz])
  unfold realDot edgeVector
  simp only [edge_inner_re]
  change ∑ i, (conj a * b * (x i * conj (x (i+1))) +
    conj a * conj b * (y i * conj (y (i+1)))).re = 0
  rw [← Complex.re_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, correlation_eq_sum, correlation_eq_sum, hx, hy]
  simp

end QuaternionMUB
