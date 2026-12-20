import AxisMoments

open scoped Quaternion ComplexConjugate Matrix BigOperators
namespace QuaternionMUB

lemma axis_re_zero (p : H) (hp : modulusSq p=1) : (axis p).re=0 := by
  simpa [axis,qI] using re_conjugate p qI hp

lemma axis_square (p : H) (hp : modulusSq p=1) : axis p*axis p = -1 := by
  have hi : qI*qI=(-1:H) := by apply QuaternionAlgebra.ext <;> norm_num [qI]
  unfold axis
  rw [← mul_assoc (p*qI*star p) (p*qI) (star p),
    ← mul_assoc (p*qI*star p) p qI, mul_assoc (p*qI) (star p) p,
    star_mul_unit p hp, mul_one, mul_assoc p qI qI, hi, mul_neg, mul_one,
    neg_mul, mul_star_unit p hp]

lemma axis_dot_self (p : H) (hp : modulusSq p=1) : (star (axis p) * axis p).re=1 := by
  have hstar : star (axis p) = -axis p := by
    have hr := axis_re_zero p hp
    apply QuaternionAlgebra.ext <;> simp [hr]
  rw [hstar, neg_mul, axis_square p hp, neg_neg]
  rfl

lemma two_constant_axes_impossible (p : Fin 6 → Fin 3 → H) (r : Fin 3)
    (hunit : ∀ b r, modulusSq (p b r) = 1)
    (hflat : ∀ b c, b ≠ c → ∃ k : ℝ, ∀ s t, modulusSq
      (quaternionOverlap (fun r => star (p b r) * p c r) s t) = k)
    (hx : ∀ b, axis (p b r) = axis (p 0 r))
    (hy : ∀ b, axis (p b (r+1)) = axis (p 0 (r+1))) : False := by
  have hzero := axes_cross_moment p r (axis (p 0 r)) (axis (p 0 (r+1))) hunit hflat
    (axis_re_zero _ (hunit 0 r)) (axis_re_zero _ (hunit 0 (r+1)))
  have h (b : Fin 6) :
      (star (axis (p b r)) * axis (p 0 r)).re *
        (star (axis (p b (r+1))) * axis (p 0 (r+1))).re = 1 := by
    rw [hx b, hy b, axis_dot_self _ (hunit 0 r), axis_dot_self _ (hunit 0 (r+1)), one_mul]
  simp_rw [h] at hzero
  norm_num at hzero

theorem first_axis_varies (p : Fin 6 → Fin 3 → H)
    (hunit : ∀ b r, modulusSq (p b r) = 1)
    (hflat : ∀ b c, b ≠ c → ∃ k : ℝ, ∀ s t, modulusSq
      (quaternionOverlap (fun r => star (p b r) * p c r) s t) = k) :
    ∃ b c, axis (p b 0) ≠ axis (p c 0) := by
  by_contra! h
  rcases another_axis_constant p hunit hflat h with h₁ | h₂
  · exact two_constant_axes_impossible p 0 hunit hflat (fun b=>h b 0) (fun b=>h₁ b 0)
  · exact two_constant_axes_impossible p 2 hunit hflat (fun b=>h₂ b 0) (fun b=>h b 0)

end QuaternionMUB
