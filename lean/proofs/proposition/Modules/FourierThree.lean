import SmallDimensions

open scoped ComplexConjugate
namespace QuaternionMUB

noncomputable def root : ℂ := ⟨-1/2, Real.sqrt 3 / 2⟩

def correlation (a b c : ℂ) : ℂ := a * conj b + b * conj c + c * conj a

lemma root_square : root * root = conj root := by
  have h := Real.sq_sqrt (show 0 ≤ (3:ℝ) by norm_num)
  apply Complex.ext
  · simp [Complex.mul_re, root]
    nlinarith
  · simp [Complex.mul_im, root]
    ring

lemma spectrum_norm (a b c : ℂ) :
    Complex.normSq (a+b+c) =
      Complex.normSq a + Complex.normSq b + Complex.normSq c + 2*(correlation a b c).re := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, correlation,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

lemma norm_root : Complex.normSq root = 1 := by
  have h := Real.sq_sqrt (show 0 ≤ (3:ℝ) by norm_num)
  rw [Complex.normSq_apply]
  dsimp [root]
  nlinarith

lemma norm_root_mul (z : ℂ) : Complex.normSq (root*z)=Complex.normSq z := by
  rw [map_mul,norm_root,one_mul]

lemma norm_conj_root_mul (z : ℂ) : Complex.normSq (conj root*z)=Complex.normSq z := by
  rw [map_mul,Complex.normSq_conj,norm_root,one_mul]

lemma weighted_correlation (a b c : ℂ) :
    correlation a (root*b) (conj root*c) = conj root * correlation a b c := by
  have h : root*root=conj root := root_square
  simp only [correlation,map_mul,starRingEnd_apply,star_star] at h ⊢
  linear_combination b * star c * h

lemma weighted_conj_correlation (a b c : ℂ) :
    correlation a (conj root*b) (root*c) = root * correlation a b c := by
  have h : conj root*conj root=root := by
    simpa using congrArg conj root_square
  simp only [correlation,map_mul,starRingEnd_apply,star_star] at h ⊢
  linear_combination b * star c * h

/-- A three-point Fourier spectrum has equal squared moduli exactly when
its nontrivial cyclic autocorrelation vanishes. -/
lemma flat_spectrum (a b c : ℂ) :
    (Complex.normSq (a+b+c) = Complex.normSq (a+root*b+conj root*c) ∧
     Complex.normSq (a+b+c) = Complex.normSq (a+conj root*b+root*c)) ↔
    correlation a b c=0 := by
  simp only [spectrum_norm, norm_root_mul, norm_conj_root_mul,
    weighted_correlation, weighted_conj_correlation]
  let z := correlation a b c
  have hr : 0<Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  change (_ + 2*z.re = _ + 2*(conj root*z).re ∧
    _ + 2*z.re = _ + 2*(root*z).re) ↔ z=0
  constructor
  · rintro ⟨h₁,h₂⟩
    simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im,root] at h₁ h₂
    have hz : z.re=0 := by linarith only [h₁,h₂]
    have hi : (Real.sqrt 3/2)*z.im=0 := by linarith only [h₁,hz]
    exact Complex.ext (by simpa using hz) (by simpa using (mul_eq_zero.mp hi).resolve_left (by positivity))
  · intro hz
    simp [hz]

lemma support_two_obstruction (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) :
    correlation a b 0 ≠ 0 := by
  simp [correlation,ha,hb]

end QuaternionMUB
