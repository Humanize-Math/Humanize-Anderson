import FixedMass.ProjectedClockForcingBootstrap

/-! The quantitative orders of the bounds in the projected clock
bootstrap when the terminal mean and covariance stay in their bands. -/

noncomputable section
namespace FixedMass

set_option maxHeartbeats 1500000 in
theorem projectedClockRate_bounds {K Λ g S A₀ A₁ B₁ Bcrude U₃ D₁ D₂ J₁ J₂ C₁ C₂ M : ℝ}
    (hK : 1 ≤ K) (hΛ : 1 ≤ Λ) (hg : 0 ≤ g) (hg₁ : g ≤ 1) (hSmall : Λ^2*g ≤ 1)
    (hS : 0 ≤ S) (hScale : S*g^2 ≤ K)
    (hA₀ : 0 ≤ A₀ ∧ A₀ ≤ K*g^2) (hA₁ : 0 ≤ A₁ ∧ A₁ ≤ K*g^2)
    (hB₁ : 0 ≤ B₁ ∧ B₁ ≤ K*g^2) (hBc : 0 ≤ Bcrude ∧ Bcrude ≤ Λ*g^2)
    (hU₃ : 0 ≤ U₃ ∧ U₃ ≤ Λ*g^4) (hD₁ : 0 ≤ D₁ ∧ D₁ ≤ Λ*g^2) (hD₂ : 0 ≤ D₂ ∧ D₂ ≤ Λ*g^2)
    (hJ₁ : 0 ≤ J₁ ∧ J₁ ≤ g^4) (hJ₂ : 0 ≤ J₂ ∧ J₂ ≤ g^4)
    (hC₁ : 0 ≤ C₁ ∧ C₁ ≤ K) (hC₂ : 0 ≤ C₂ ∧ C₂ ≤ K) (hM : 0 ≤ M ∧ M ≤ Λ*g) :
    let b := B₁+J₂+(4*C₂)*(U₃/2+(A₁+M)*Bcrude)/2
    let E := D₁+J₁+C₁*A₀^2*S+C₁*((4*C₂)*D₂*(A₁+M))+
      C₁*(D₂/2+(J₂+(4*C₂)*(U₃/2+A₁*b)/2)*S)
    let k := C₁*A₀+C₁*((4*C₂)*b/2)
    let F := 2*E*Real.exp (2*k*S)
    let C₀ := 64*K^6*Real.exp (30*K^5)
    let C₃ := 1+2*K*(1/2+(K+C₀)*(7*K^2+1))
    F ≤ C₀*Λ*g^2 ∧
      J₂+(4*C₂)*(U₃/2+(A₁+F)*(b+D₂))/2 ≤ C₃*Λ^2*g^4 := by
  intro b E k F C₀ C₃
  obtain ⟨hA₀nonneg,hA₀Bound⟩ := hA₀
  obtain ⟨hA₁nonneg,hA₁Bound⟩ := hA₁
  obtain ⟨hB₁nonneg,hB₁Bound⟩ := hB₁
  obtain ⟨hBcnonneg,hBcBound⟩ := hBc
  obtain ⟨hU₃nonneg,hU₃Bound⟩ := hU₃
  obtain ⟨hD₁nonneg,hD₁Bound⟩ := hD₁
  obtain ⟨hD₂nonneg,hD₂Bound⟩ := hD₂
  obtain ⟨hJ₁nonneg,hJ₁Bound⟩ := hJ₁
  obtain ⟨hJ₂nonneg,hJ₂Bound⟩ := hJ₂
  obtain ⟨hC₁nonneg,hC₁Bound⟩ := hC₁
  obtain ⟨hC₂nonneg,hC₂Bound⟩ := hC₂
  obtain ⟨hMnonneg,hMBound⟩ := hM
  let x := g^2
  have hx : 0 ≤ x := sq_nonneg _
  have hx₁ : x ≤ 1 := pow_le_one₀ hg hg₁
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hΛ₀ : 0 ≤ Λ := zero_le_one.trans hΛ
  have hΛg : Λ*g ≤ 1 := (mul_le_mul_of_nonneg_right ((pow_one Λ).symm.le.trans
    (pow_le_pow_right₀ hΛ (by decide : (1:ℕ) ≤ 2))) hg).trans hSmall
  have hΛx : Λ*x ≤ 1 := by
    change Λ*g^2 ≤ 1
    calc
      _ = (Λ*g)*g := by ring
      _ ≤ 1 := (mul_le_of_le_one_left hg hΛg).trans hg₁
  change S*x ≤ K at hScale
  change A₀ ≤ K*x at hA₀Bound
  change A₁ ≤ K*x at hA₁Bound
  change B₁ ≤ K*x at hB₁Bound
  change Bcrude ≤ Λ*x at hBcBound
  change D₁ ≤ Λ*x at hD₁Bound
  change D₂ ≤ Λ*x at hD₂Bound
  have hKm : 0 ≤ K-1 := sub_nonneg.mpr hK
  have hg4 : g^4 = x^2 := by dsimp only [x]; ring
  have hxx : x^2 ≤ x := by simpa only [pow_two] using mul_le_of_le_one_left hx hx₁
  rw [hg4] at hJ₁Bound hJ₂Bound hU₃Bound
  have hE₀ : 0 ≤ E := by dsimp only [E,b]; positivity
  have hb₀ : 0 ≤ b := by dsimp only [b]; positivity
  have hAM : A₁+M ≤ K+1 := by
    have h := hA₁Bound.trans (mul_le_of_le_one_right hK₀ hx₁)
    exact add_le_add h (hMBound.trans hΛg)
  have hAMbc : (A₁+M)*Bcrude ≤ (K+1)*x := by
    refine (mul_le_mul (add_le_add hA₁Bound hMBound) hBcBound hBcnonneg (by positivity)).trans ?_
    change (K*x+Λ*g)*(Λ*x) ≤ _
    calc
      _ = (K*(Λ*x)+Λ^2*g)*x := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (add_le_add (mul_le_of_le_one_right hK₀ hΛx) hSmall) hx
  have hU₃' : U₃ ≤ x := by
    refine hU₃Bound.trans ?_
    exact (show Λ*x^2 = (Λ*x)*x by ring).le.trans (mul_le_of_le_one_left hx hΛx)
  have hJ₂' : J₂ ≤ x := hJ₂Bound.trans hxx
  have hb : b ≤ 7*K^2*x := by
    have hU : 0 ≤ U₃/2+(A₁+M)*Bcrude := by positivity
    have h := mul_le_mul hC₂Bound (add_le_add (div_le_div_of_nonneg_right hU₃' (by norm_num)) hAMbc) hU hK₀
    dsimp only [b]
    change B₁+J₂+4*C₂*(U₃/2+(A₁+M)*Bcrude)/2 ≤ _
    have hKx : 0 ≤ (K-1)*x := mul_nonneg (sub_nonneg.mpr hK) hx
    have hKKx : 0 ≤ K*(K-1)*x := mul_nonneg (mul_nonneg hK₀ (sub_nonneg.mpr hK)) hx
    nlinarith only [h,hB₁Bound,hJ₂',hKx,hKKx]
  have hKpower (i j : ℕ) (hij : i ≤ j) : K^i ≤ K^j := pow_le_pow_right₀ hK hij
  have hk : k ≤ 15*K^4*x := by
    have h1 := mul_le_mul hC₁Bound hA₀Bound hA₀nonneg hK₀
    have h2 := mul_le_mul (mul_le_mul hC₁Bound hC₂Bound hC₂nonneg hK₀) hb hb₀ (mul_nonneg hK₀ hK₀)
    have h3 := mul_le_mul_of_nonneg_right (hKpower 2 4 (by decide)) hx
    calc
      k = C₁*A₀+2*((C₁*C₂)*b) := by dsimp only [k]; ring
      _ ≤ K*(K*x)+2*((K*K)*(7*K^2*x)) := add_le_add h1 (mul_le_mul_of_nonneg_left h2 (by norm_num))
      _ = K^2*x+14*K^4*x := by ring
      _ ≤ K^4*x+14*K^4*x := add_le_add_right h3 _
      _ = _ := by ring
  have hSc : 0 ≤ S*x := mul_nonneg hS hx
  have hExp : Real.exp (2*k*S) ≤ Real.exp (30*K^5) := by
    apply Real.exp_le_exp.mpr
    have h1 := mul_le_mul_of_nonneg_right hk hS
    have h2 := mul_le_mul_of_nonneg_left hScale (by positivity : 0 ≤ 15*K^4)
    nlinarith only [h1,h2]
  have hE₁ : D₁+J₁ ≤ 2*(Λ*x) := by
    have h := hJ₁Bound.trans hxx
    have hxΛ := le_mul_of_one_le_left hx hΛ
    linarith only [h,hD₁Bound,hxΛ]
  have hE₂ : C₁*A₀^2*S ≤ K^4*x := by
    have h := mul_le_mul_of_nonneg_right (mul_le_mul hC₁Bound
      (pow_le_pow_left₀ hA₀nonneg hA₀Bound 2) (sq_nonneg _) hK₀) hS
    have h' := mul_le_mul_of_nonneg_left hScale (by positivity : 0 ≤ K^3*x)
    nlinarith only [h,h']
  have hE₃ : C₁*((4*C₂)*D₂*(A₁+M)) ≤ 8*K^3*(Λ*x) := by
    have hFour : (4*C₂)*D₂ ≤ (4*K)*(Λ*x) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hC₂Bound (by norm_num : (0:ℝ) ≤ 4)) hD₂Bound hD₂nonneg (by positivity)
    have hProd : (4*C₂)*D₂*(A₁+M) ≤ ((4*K)*(Λ*x))*(2*K) :=
      mul_le_mul hFour (hAM.trans (by linarith)) (by positivity) (by positivity)
    exact (mul_le_mul hC₁Bound hProd (by positivity) hK₀).trans_eq (by ring)
  have hBc' : A₁*b ≤ 7*K^3*x^2 := by
    have h := mul_le_mul hA₁Bound hb hb₀ (by positivity)
    nlinarith only [h]
  have hInv : J₂+(4*C₂)*(U₃/2+A₁*b)/2 ≤ 16*K^4*Λ*x^2 := by
    have hU : U₃/2+A₁*b ≤ (Λ/2+7*K^3)*x^2 := by
      exact (add_le_add (div_le_div_of_nonneg_right hU₃Bound (by norm_num : (0:ℝ) ≤ 2)) hBc').trans_eq (by ring)
    have h := mul_le_mul hC₂Bound hU (by positivity) hK₀
    have hJ := hJ₂Bound
    have hW : (1+K*Λ+14*K^4)*x^2 ≤ 16*K^4*Λ*x^2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      have h1 := hKpower 0 4 (by decide)
      have h2 := mul_le_mul_of_nonneg_right (hKpower 1 4 (by decide)) hΛ₀
      have h3 := le_mul_of_one_le_right (pow_nonneg hK₀ 4) hΛ
      norm_num only [pow_zero,pow_one] at h1 h2
      linarith only [h1,h2,h3]
    nlinarith only [h,hJ,hW]
  have hE₄ : C₁*(D₂/2+(J₂+(4*C₂)*(U₃/2+A₁*b)/2)*S) ≤ K*(Λ*x)+16*K^6*(Λ*x) := by
    have h1 := mul_le_mul_of_nonneg_right hInv hS
    have h2 := mul_le_mul_of_nonneg_left hScale (by positivity : 0 ≤ 16*K^4*(Λ*x))
    have h3 : D₂/2+(J₂+(4*C₂)*(U₃/2+A₁*b)/2)*S ≤ Λ*x+16*K^5*(Λ*x) := by
      nlinarith only [h1,h2,hD₂Bound,mul_nonneg hΛ₀ hx]
    have h := mul_le_mul hC₁Bound h3 (by positivity) hK₀
    nlinarith only [h]
  have hE : E ≤ 32*K^6*(Λ*x) := by
    have h1 := mul_le_mul_of_nonneg_right (hKpower 0 6 (by decide)) (mul_nonneg hΛ₀ hx)
    have h2 := mul_le_mul_of_nonneg_right (hKpower 4 6 (by decide)) (mul_nonneg hΛ₀ hx)
    have h3 := mul_le_mul_of_nonneg_right (hKpower 3 6 (by decide)) (mul_nonneg hΛ₀ hx)
    have h4 := mul_le_mul_of_nonneg_right (hKpower 1 6 (by decide)) (mul_nonneg hΛ₀ hx)
    have h5 := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hx hΛ) (pow_nonneg hK₀ 4)
    norm_num only [pow_zero,one_mul,pow_one] at h1 h4
    calc
      E ≤ 2*(Λ*x)+K^4*x+8*K^3*(Λ*x)+(K*(Λ*x)+16*K^6*(Λ*x)) :=
        add_le_add (add_le_add (add_le_add hE₁ hE₂) hE₃) hE₄
      _ ≤ 2*(K^6*(Λ*x))+K^6*(Λ*x)+8*(K^6*(Λ*x))+(K^6*(Λ*x)+16*K^6*(Λ*x)) := by
        exact add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num))
          (h5.trans h2)) ((show 8*K^3*(Λ*x)=8*(K^3*(Λ*x)) by ring).le.trans
          (mul_le_mul_of_nonneg_left h3 (by norm_num)))) (add_le_add_right h4 _)
      _ = 28*(K^6*(Λ*x)) := by ring
      _ ≤ 32*(K^6*(Λ*x)) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = _ := by ring
  have hF : F ≤ C₀*Λ*x := by
    have h := mul_le_mul (mul_le_mul_of_nonneg_left hE (by norm_num : (0:ℝ) ≤ 2)) hExp
      (Real.exp_nonneg _) (by positivity)
    dsimp only [F,C₀]
    nlinarith only [h]
  have hF₀ : 0 ≤ F := by dsimp only [F]; positivity
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  have hΛsq : Λ ≤ Λ^2 := (pow_one Λ).symm.le.trans (pow_le_pow_right₀ hΛ (by decide))
  have hAX : A₁+F ≤ (K+C₀)*(Λ*x) := by
    have h := hA₁Bound.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hx hΛ) hK₀)
    linarith only [h,hF]
  have hBX : b+D₂ ≤ (7*K^2+1)*(Λ*x) := by
    have h := hb.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hx hΛ) (by positivity))
    linarith only [h,hD₂Bound]
  have hFin : (A₁+F)*(b+D₂) ≤ (K+C₀)*(7*K^2+1)*(Λ^2*g^4) := by
    have h := mul_le_mul hAX hBX (add_nonneg hb₀ hD₂nonneg) (by positivity)
    rw [hg4]
    nlinarith only [h]
  rw [← hg4] at hU₃Bound hJ₂Bound
  have hFin' := mul_le_mul hC₂Bound (add_le_add (div_le_div_of_nonneg_right (hU₃Bound.trans
    (mul_le_mul_of_nonneg_right hΛsq (by positivity))) (by norm_num : (0:ℝ) ≤ 2)) hFin)
    (by positivity) hK₀
  have hJF : J₂ ≤ Λ^2*g^4 := hJ₂Bound.trans (le_mul_of_one_le_left (by positivity)
    (one_le_pow₀ hΛ))
  refine ⟨hF,?_⟩
  dsimp only [C₃]
  nlinarith only [hFin',hJF]

end FixedMass

