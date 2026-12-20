import DephasedThree

open scoped Quaternion ComplexConjugate BigOperators
namespace QuaternionMUB

def complexPart (q : H) : ℂ := ⟨q.re, q.imI⟩
def perpendicularPart (q : H) : ℂ := ⟨q.imJ, q.imK⟩
def axis (q : H) : H := q * qI * star q

lemma parts_reconstruct (q : H) :
    fromParts (complexPart q) (perpendicularPart q) = q := rfl

lemma star_mul_unit (q : H) (hq : modulusSq q = 1) : star q * q = 1 := by
  apply QuaternionAlgebra.ext <;>
    simp
  all_goals nlinarith [hq, show modulusSq q = q.re^2+q.imI^2+q.imJ^2+q.imK^2 from rfl]

lemma mul_star_unit (q : H) (hq : modulusSq q = 1) : q * star q = 1 := by
  apply QuaternionAlgebra.ext <;>
    simp
  all_goals nlinarith [hq, show modulusSq q = q.re^2+q.imI^2+q.imJ^2+q.imK^2 from rfl]

lemma commutes_with_qI_iff (q : H) :
    q * qI = qI * q ↔ perpendicularPart q = 0 := by
  rw [QuaternionAlgebra.ext_iff, Complex.ext_iff]
  simp [perpendicularPart, qI]
  constructor
  · rintro ⟨hK, hJ⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hJ, hK⟩
    simp [hJ, hK]

lemma equal_axes_iff (p q : H) (hp : modulusSq p = 1) (hq : modulusSq q = 1) :
    axis p = axis q ↔ perpendicularPart (star p * q) = 0 := by
  rw [← commutes_with_qI_iff]
  have hp' := star_mul_unit p hp
  have hp'' := mul_star_unit p hp
  have hq' := star_mul_unit q hq
  have hq'' := mul_star_unit q hq
  constructor
  · intro h
    have he := congrArg (fun x => star p * x * q) h
    simpa only [axis, ← mul_assoc, hp', one_mul, mul_assoc (star p * q * qI),
      hq', mul_one] using he.symm
  · intro h
    unfold axis
    calc
      p * qI * star p = p * (qI * (star p * q)) * star q := by
        rw [← mul_assoc qI (star p) q, ← mul_assoc p (qI * star p) q,
          mul_assoc (p * (qI * star p)) q (star q), hq'', mul_one,
          mul_assoc p qI (star p)]
      _ = q * qI * star q := by
        rw [← h, ← mul_assoc p (star p * q) qI,
          ← mul_assoc p (star p) q, hp'', one_mul]

lemma pair_equal_axis (p q : Fin 3 → H)
    (hp : ∀ r, modulusSq (p r) = 1) (hq : ∀ r, modulusSq (q r) = 1)
    (hflat : ∃ k : ℝ, ∀ s t, modulusSq
      (quaternionOverlap (fun r => star (p r) * q r) s t) = k)
    (hzero : axis (p 0) = axis (q 0)) :
    axis (p 1) = axis (q 1) ∨ axis (p 2) = axis (q 2) := by
  let z := fun r => star (p r) * q r
  have hform : (fun r => fromParts (complexPart (z r)) (perpendicularPart (z r))) = z := by
    funext r
    exact parts_reconstruct (z r)
  have hf := (flat_quaternion_fourier (complexPart ∘ z) (perpendicularPart ∘ z))
  have hh : correlation (perpendicularPart (z 0))
      (perpendicularPart (z 1)) (perpendicularPart (z 2)) = 0 := by
    apply (hf.mp ?_).2
    simpa only [Function.comp_apply, hform] using hflat
  have h0 : perpendicularPart (z 0) = 0 := (equal_axes_iff _ _ (hp 0) (hq 0)).mp hzero
  simpa only [Function.comp_apply, equal_axes_iff _ _ (hp 1) (hq 1), equal_axes_iff _ _ (hp 2) (hq 2)]
    using (two_nonzero_not_flat (perpendicularPart ∘ z) hh).1 h0

lemma one_coordinate_constant {ι A B : Type*} (x : ι → A) (y : ι → B)
    (h : ∀ i j, i ≠ j → x i = x j ∨ y i = y j) :
    (∀ i j, x i = x j) ∨ (∀ i j, y i = y j) := by
  classical
  by_cases hx : ∀ i j, x i = x j
  · exact Or.inl hx
  · push Not at hx
    obtain ⟨a, b, hab⟩ := hx
    have hyab : y a = y b := (h a b (fun he => hab (congrArg x he))).resolve_left hab
    have hy (c : ι) : y a = y c := by
      by_cases hac : x a = x c
      · have hbc : x b ≠ x c := fun he => hab (hac.trans he.symm)
        exact hyab.trans ((h b c (fun he => hbc (congrArg x he))).resolve_left hbc)
      · exact (h a c (fun he => hac (congrArg x he))).resolve_left hac
    exact Or.inr (fun i j => (hy i).symm.trans (hy j))

theorem another_axis_constant {ι : Type*} (p : ι → Fin 3 → H)
    (hunit : ∀ b r, modulusSq (p b r) = 1)
    (hflat : ∀ b c, b ≠ c → ∃ k : ℝ, ∀ s t, modulusSq
      (quaternionOverlap (fun r => star (p b r) * p c r) s t) = k)
    (hzero : ∀ b c, axis (p b 0) = axis (p c 0)) :
    (∀ b c, axis (p b 1) = axis (p c 1)) ∨
    (∀ b c, axis (p b 2) = axis (p c 2)) :=
  one_coordinate_constant _ _ (fun b c hbc =>
    pair_equal_axis _ _ (hunit b) (hunit c) (hflat b c hbc) (hzero b c))

end QuaternionMUB
