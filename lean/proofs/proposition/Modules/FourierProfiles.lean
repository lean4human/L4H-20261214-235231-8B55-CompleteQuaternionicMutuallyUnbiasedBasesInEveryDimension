import QuaternionFourier

open Matrix Finset
open scoped Quaternion ComplexConjugate BigOperators
namespace QuaternionMUB

noncomputable def spectrum (x : Fin 3 → ℂ) (p : Fin 3) : ℂ :=
  ∑ r, x r * wave (r*p)

noncomputable def quaternionOverlap (q : Fin 3 → H) (s t : Fin 3) : H :=
  ∑ r, fromParts (conj (wave (r*s))) 0 * q r * fromParts (wave (r*t)) 0

lemma frequency_arithmetic (r s t : Fin 3) :
    -(r*s)+r*t=r*(t-s) ∧ -(r*s)+(-(r*t))=r*(-s-t) := by
  revert r s t
  decide

lemma overlap_parts (x y : Fin 3 → ℂ) (s t : Fin 3) :
    quaternionOverlap (fun r=>fromParts (x r) (y r)) s t =
      fromParts (spectrum x (t-s)) (spectrum y (-s-t)) := by
  unfold quaternionOverlap spectrum
  have he (r : Fin 3) : fromParts (conj (wave (r*s))) 0 * fromParts (x r) (y r) * fromParts (wave (r*t)) 0 =
      fromParts (x r*wave (r*(t-s))) (y r*wave (r*(-s-t))) := by
    rw [sandwich_parts,wave_conj,wave_conj]
    have h₁ : wave (-(r*s)) * x r * wave (r*t)=x r*wave (r*(t-s)) := by
      rw [mul_comm _ (x r), mul_assoc, wave_mul, (frequency_arithmetic r s t).1]
    have h₂ : wave (-(r*s)) * y r * wave (-(r*t))=y r*wave (r*(-s-t)) := by
      rw [mul_comm _ (y r), mul_assoc, wave_mul, (frequency_arithmetic r s t).2]
    rw [h₁,h₂]
  simp only [he,Fin.sum_univ_three,fromParts_add]

lemma flat_overlap_parts (x y : Fin 3 → ℂ) :
    (∃ k : ℝ, ∀ s t, modulusSq (quaternionOverlap (fun r=>fromParts (x r) (y r)) s t)=k) ↔
      (∀ p, Complex.normSq (spectrum x p)=Complex.normSq (spectrum x 0)) ∧
      (∀ q, Complex.normSq (spectrum y q)=Complex.normSq (spectrum y 0)) := by
  simp only [overlap_parts,modulus_parts]
  constructor
  · rintro ⟨k,hk⟩
    have H (p q : Fin 3) : Complex.normSq (spectrum x p) + Complex.normSq (spectrum y q)=k := by
      obtain ⟨s,t,hs,ht⟩ := pair_frequencies p q
      simpa only [hs,ht] using hk s t
    constructor
    · intro p
      linarith only [H p 0,H 0 0]
    · intro q
      linarith only [H 0 q,H 0 0]
  · rintro ⟨hx,hy⟩
    exact ⟨_,fun s t=>congrArg₂ (·+·) (hx (t-s)) (hy (-s-t))⟩

lemma flat_spectrum_iff (x : Fin 3 → ℂ) :
    (∀ p, Complex.normSq (spectrum x p)=Complex.normSq (spectrum x 0)) ↔
      correlation (x 0) (x 1) (x 2)=0 := by
  rw [←flat_spectrum]
  have h₀ : spectrum x 0=x 0+x 1+x 2 := by simp [spectrum,wave,Fin.sum_univ_three]
  have h₁ : spectrum x 1=x 0+root*x 1+conj root*x 2 := by
    simp [spectrum,wave,Fin.sum_univ_three,mul_comm]
  have h₂ : spectrum x 2=x 0+conj root*x 1+root*x 2 := by
    change ∑ r, x r * wave (r*2)=_
    rw [Fin.sum_univ_three]
    change x 0*1+x 1*conj root+x 2*root=_
    ring
  constructor
  · intro h
    exact ⟨(by simpa only [h₁,h₀] using (h 1).symm), (by simpa only [h₂,h₀] using (h 2).symm)⟩
  · rintro ⟨h₁',h₂'⟩ p
    fin_cases p
    · rfl
    · change Complex.normSq (spectrum x 1)=Complex.normSq (spectrum x 0)
      simpa only [h₁,h₀] using h₁'.symm
    · change Complex.normSq (spectrum x 2)=Complex.normSq (spectrum x 0)
      simpa only [h₂,h₀] using h₂'.symm

theorem flat_quaternion_fourier (x y : Fin 3 → ℂ) :
    (∃ k : ℝ, ∀ s t, modulusSq (quaternionOverlap (fun r=>fromParts (x r) (y r)) s t)=k) ↔
      correlation (x 0) (x 1) (x 2)=0 ∧ correlation (y 0) (y 1) (y 2)=0 := by
  rw [flat_overlap_parts,flat_spectrum_iff,flat_spectrum_iff]

end QuaternionMUB
