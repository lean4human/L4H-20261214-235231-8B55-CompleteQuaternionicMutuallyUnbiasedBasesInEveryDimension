import AxisVariation

open scoped Quaternion ComplexConjugate Matrix BigOperators
namespace QuaternionMUB

lemma anticommutes_with_qI_iff (q : H) :
    qI * q = -(q * qI) ↔ complexPart q = 0 := by
  rw [QuaternionAlgebra.ext_iff, Complex.ext_iff]
  simp [complexPart, qI]
  constructor
  · rintro ⟨hI,hR⟩
    exact ⟨by linarith,by linarith⟩
  · rintro ⟨hR,hI⟩
    simp [hR,hI]

lemma opposite_axes_iff (p q : H) (hp : modulusSq p=1) (hq : modulusSq q=1) :
    axis p = -axis q ↔ complexPart (star p*q) = 0 := by
  rw [← anticommutes_with_qI_iff]
  have hleft : star p * axis p * q = qI * (star p*q) := by
    unfold axis
    rw [← mul_assoc (star p) (p*qI) (star p), ← mul_assoc (star p) p qI,
      star_mul_unit p hp, one_mul, mul_assoc]
  have hright : star p * axis q * q = (star p*q)*qI := by
    unfold axis
    rw [mul_assoc (star p) _ q, mul_assoc (q*qI) (star q) q,
      star_mul_unit q hq, mul_one, ← mul_assoc]
  have hneg : star p * (-axis q) * q = -((star p*q)*qI) := by
    rw [mul_neg, neg_mul, hright]
  constructor
  · intro h
    rw [← hleft, ← hneg, h]
  · intro h
    have he : star p * axis p * q = star p * (-axis q) * q := by
      rw [hleft, hneg, h]
    have cancel (z : H) : p * (star p * z * q) * star q = z := by
      calc
        p * (star p * z * q) * star q = ((p * star p)*z)*(q*star q) := by
          simp only [mul_assoc]
        _ = z := by rw [mul_star_unit p hp, mul_star_unit q hq, one_mul, mul_one]
    simpa only [cancel] using congrArg (fun v => p*v*star q) he

lemma pair_opposite_axis (p q : Fin 3 → H)
    (hp : ∀ r, modulusSq (p r) = 1) (hq : ∀ r, modulusSq (q r) = 1)
    (hflat : ∃ k : ℝ, ∀ s t, modulusSq
      (quaternionOverlap (fun r => star (p r) * q r) s t) = k)
    (hzero : axis (p 0) = -axis (q 0)) :
    axis (p 1) = -axis (q 1) ∨ axis (p 2) = -axis (q 2) := by
  let z := fun r => star (p r) * q r
  have hform : (fun r => fromParts (complexPart (z r)) (perpendicularPart (z r))) = z := by
    funext r
    exact parts_reconstruct (z r)
  have hf := (flat_quaternion_fourier (complexPart ∘ z) (perpendicularPart ∘ z))
  have hh : correlation (complexPart (z 0))
      (complexPart (z 1)) (complexPart (z 2)) = 0 := by
    apply (hf.mp ?_).1
    simpa only [Function.comp_apply, hform] using hflat
  have h0 : complexPart (z 0) = 0 := (opposite_axes_iff _ _ (hp 0) (hq 0)).mp hzero
  simpa only [Function.comp_apply, opposite_axes_iff _ _ (hp 1) (hq 1),
    opposite_axes_iff _ _ (hp 2) (hq 2)]
    using (two_nonzero_not_flat (complexPart ∘ z) hh).1 h0

end QuaternionMUB
