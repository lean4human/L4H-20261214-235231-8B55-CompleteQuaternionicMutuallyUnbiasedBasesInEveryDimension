import FourierThree

open scoped Quaternion ComplexConjugate BigOperators
namespace QuaternionMUB

def fromParts (x y : ℂ) : H := ⟨x.re,x.im,y.re,y.im⟩

lemma modulus_parts (x y : ℂ) :
    modulusSq (fromParts x y)=Complex.normSq x+Complex.normSq y := by
  unfold modulusSq fromParts
  rw [Complex.normSq_apply,Complex.normSq_apply]
  dsimp
  ring

lemma fromParts_add (a b c d : ℂ) :
    fromParts (a+b) (c+d)=fromParts a c+fromParts b d := by
  apply QuaternionAlgebra.ext <;> rfl

lemma sandwich_parts (a b x y : ℂ) :
    fromParts a 0*fromParts x y*fromParts b 0=fromParts (a*x*b) (a*y*conj b) := by
  apply QuaternionAlgebra.ext <;>
    simp [fromParts,Complex.mul_re,Complex.mul_im] <;> ring_nf <;> simp

lemma root_conj_mul : root*conj root=1 := by
  rw [Complex.mul_conj,norm_root]
  norm_num

lemma conj_root_square : conj root * conj root = root := by
  simpa using congrArg conj root_square

noncomputable def wave (r : Fin 3) : ℂ := ![1,root,conj root] r

lemma wave_mul (r s : Fin 3) : wave r*wave s=wave (r+s) := by
  fin_cases r <;> fin_cases s <;>
    simp [wave,root_square,root_conj_mul,show conj root*root=1 by rw [mul_comm,root_conj_mul],conj_root_square]

lemma wave_conj (r : Fin 3) : conj (wave r)=wave (-r) := by
  fin_cases r <;> simp [wave]

lemma pair_frequencies (p q : Fin 3) : ∃ s t : Fin 3, t-s=p ∧ -s-t=q := by
  revert p q
  decide

end QuaternionMUB
