import PhaseRestriction

open scoped Quaternion BigOperators
namespace QuaternionMUB

lemma three_units_conjugate (a b : H)
    (ha : modulusSq a=1) (hb : modulusSq b=1) (hs : 1+a+b=0) :
    a.re=(-1:ℝ)/2 ∧ b=star a := by
  have hb' : b=-(1+a) := eq_neg_of_add_eq_zero_right hs
  have hm : modulusSq (-(1+a))=modulusSq a+2*a.re+1 := by
    simp [modulusSq]
    ring
  rw [hb',hm,ha] at hb
  have hr : a.re=(-1:ℝ)/2 := by linarith
  refine ⟨hr,?_⟩
  rw [hb']
  apply QuaternionAlgebra.ext <;> simp
  linarith

lemma dephased_determined (M : Matrix (Fin 3) (Fin 3) H)
    (hr : ∀ j,M 0 j=1) (hc : ∀ i,M i 0=1)
    (hu : ∀ i j,modulusSq (M i j)=1)
    (hsr : ∀ i, i≠0 → (∑ j,M i j)=0)
    (hsc : ∀ j, j≠0 → (∑ i,M i j)=0) :
    let a := M 1 1
    a.re=(-1:ℝ)/2 ∧ M=!![1,1,1; 1,a,star a; 1,star a,a] := by
  let a := M 1 1
  have h1 : 1+a+M 1 2=0 := by simpa [Fin.sum_univ_three,hc,a,add_assoc] using hsr 1 (by decide)
  have h2 : 1+a+M 2 1=0 := by simpa [Fin.sum_univ_three,hr,a,add_assoc] using hsc 1 (by decide)
  obtain ⟨ha,h12⟩ := three_units_conjugate a (M 1 2) (hu 1 1) (hu 1 2) h1
  obtain ⟨_,h21⟩ := three_units_conjugate a (M 2 1) (hu 1 1) (hu 2 1) h2
  have h3 : 1+star a+M 2 2=0 := by simpa [Fin.sum_univ_three,hc,h21,add_assoc] using hsr 2 (by decide)
  obtain ⟨_,h22⟩ := three_units_conjugate (star a) (M 2 2) (by simpa [modulusSq] using hu 1 1) (hu 2 2) h3
  refine ⟨ha,?_⟩
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j
  · exact hr 0
  · exact hr 1
  · exact hr 2
  · exact hc 1
  · rfl
  · exact h12
  · exact hc 2
  · exact h21
  · simpa using h22

end QuaternionMUB
