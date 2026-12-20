import FourierProfiles

open scoped Quaternion ComplexConjugate BigOperators
namespace QuaternionMUB

lemma two_nonzero_not_flat (z : Fin 3 → ℂ) (hz : correlation (z 0) (z 1) (z 2)=0) :
    (z 0=0 → z 1=0 ∨ z 2=0) ∧
    (z 1=0 → z 0=0 ∨ z 2=0) ∧
    (z 2=0 → z 0=0 ∨ z 1=0) := by
  refine ⟨?_,?_,?_⟩
  · intro h
    simpa [correlation,h] using hz
  · intro h
    have hh : z 2=0 ∨ z 0=0 := by simpa [correlation,h] using hz
    exact hh.symm
  · intro h
    simpa [correlation,h] using hz

lemma zero_component_or (x y : Fin 3 → ℂ)
    (hnot : ∀ r, ¬ (x r=0 ∧ y r=0)) (hp : ∀ r, x r=0 ∨ y r=0)
    (hx : correlation (x 0) (x 1) (x 2)=0) (hy : correlation (y 0) (y 1) (y 2)=0) :
    (∀ r,x r=0) ∨ (∀ r,y r=0) := by
  obtain ⟨hx₀,hx₁,hx₂⟩ := two_nonzero_not_flat x hx
  obtain ⟨hy₀,hy₁,hy₂⟩ := two_nonzero_not_flat y hy
  have hn₀ := hnot 0
  have hn₁ := hnot 1
  have hn₂ := hnot 2
  rcases hp 0 with h0 | h0 <;> rcases hp 1 with h1 | h1 <;> rcases hp 2 with h2 | h2
  · left
    intro r
    fin_cases r
    · exact h0
    · exact h1
    · exact h2
  · exfalso
    exact (hy₂ h2).elim (fun h=>hn₀ ⟨h0,h⟩) (fun h=>hn₁ ⟨h1,h⟩)
  · exfalso
    exact (hy₁ h1).elim (fun h=>hn₀ ⟨h0,h⟩) (fun h=>hn₂ ⟨h2,h⟩)
  · exfalso
    exact (hx₀ h0).elim (fun h=>hn₁ ⟨h,h1⟩) (fun h=>hn₂ ⟨h,h2⟩)
  · exfalso
    exact (hy₀ h0).elim (fun h=>hn₁ ⟨h1,h⟩) (fun h=>hn₂ ⟨h2,h⟩)
  · exfalso
    exact (hx₁ h1).elim (fun h=>hn₀ ⟨h,h0⟩) (fun h=>hn₂ ⟨h,h2⟩)
  · exfalso
    exact (hx₂ h2).elim (fun h=>hn₀ ⟨h,h0⟩) (fun h=>hn₁ ⟨h,h1⟩)
  · right
    intro r
    fin_cases r
    · exact h0
    · exact h1
    · exact h2

theorem unmixed_phases (x y : Fin 3 → ℂ)
    (hunit : ∀ r,modulusSq (fromParts (x r) (y r))=1) (hp : ∀ r, x r=0 ∨ y r=0)
    (hflat : ∃ k : ℝ, ∀ s t, modulusSq (quaternionOverlap (fun r=>fromParts (x r) (y r)) s t)=k) :
    (∀ r,x r=0) ∨ (∀ r,y r=0) := by
  have hnot (r : Fin 3) : ¬ (x r=0 ∧ y r=0) := by
    rintro ⟨hx,hy⟩
    have h := hunit r
    rw [modulus_parts,hx,hy] at h
    norm_num at h
  obtain ⟨hx,hy⟩ := (flat_quaternion_fourier x y).mp hflat
  exact zero_component_or x y hnot hp hx hy

end QuaternionMUB
