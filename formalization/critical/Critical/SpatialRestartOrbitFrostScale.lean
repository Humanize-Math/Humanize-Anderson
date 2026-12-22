import Critical.SpatialRestartOrbitFrostWholePrice

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.FlatBoard
open Filter Set Topology
set_option maxHeartbeats 550000
variable {N A ξ ρ θ α D x y z C t : ℝ}

structure FrostScale (N A ξ ρ θ : ℝ) : Prop where
  large : 8192 ≤ N
  low : N ≤ A
  xi : 0 < ξ
  threshold : 8192 ≤ N^(ξ/512)
  basic : 8192*Real.exp 1*N^(ξ/512) ≤ N
  cover : 80*A^(θ/2:ℝ) ≤ N^((ξ/4)/16)/4
  grow : N^(ξ/100000) ≤ N^((ξ/4)/16)/4
  loss : ∀ x : ℝ, N^(ξ/100000) ≤ x →
    frostLoss A N ξ ρ x ≤ Real.exp (-(ρ/2*x))

theorem frost_schedule (hξ : 0 < ξ) (hu : ξ ≤ 1) (hρ : 0 < ρ)
    (hθ : 0 < θ) (ht : θ ≤ ξ/100000) :
    ∀ᶠ N in atTop, ∀ {A : ℝ}, N ≤ A → A ≤ 2*N → FrostScale N A ξ ρ θ := by
  let δ := (ξ/100000)/2
  have hd : 0 < δ := by unfold δ; positivity
  have hg := ((isLittleO_log_rpow_atTop hd).tendsto_div_nhds_zero.const_mul (666:ℝ))
  rw [mul_zero] at hg
  filter_upwards [eventually_ge_atTop (8192:ℝ),hg.eventually (ge_mem_nhds zero_lt_one),
    (tendsto_rpow_atTop (by positivity : 0 < ξ/512)).eventually (eventually_ge_atTop 8192),
    (tendsto_rpow_atTop (by linarith only [hu] : 0 < 1-ξ/512)).eventually
      (eventually_ge_atTop (8192*Real.exp 1)),
    (tendsto_rpow_atTop (by linarith only [hξ] : 0 < (ξ/4)/16-ξ/100000)).eventually
      (eventually_ge_atTop 640),
    (tendsto_rpow_atTop hd).eventually (eventually_ge_atTop (4/ρ))]
    with N hn hg hn' hb hk hc A hA hA'
  have h₁ : 1 ≤ N := by linarith only [hn]
  have hN := zero_lt_one.trans_le h₁
  have ha := hN.trans_le hA
  have he : 640*N^(ξ/100000) ≤ N^((ξ/4)/16) :=
    (mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ N^(ξ/100000))).trans_eq
      (by rw [←Real.rpow_add hN, sub_add_cancel])
  refine ⟨hn,hA,hξ,hn',?_,?_,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ N^(ξ/512))).trans_eq
      (by rw [←Real.rpow_add hN,sub_add_cancel,Real.rpow_one])
  · have hh : A^(θ/2:ℝ) ≤ 2*N^(ξ/100000) := by
      refine (Real.rpow_le_rpow ha.le hA' (by positivity : (0:ℝ) ≤ θ/2)).trans ?_
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hN.le]
      have h₂ : (2:ℝ)^(θ/2:ℝ) ≤ 2 := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
          (by norm_num : (1:ℝ) ≤ 2) (by linarith only [ht,hu] : θ/2 ≤ 1)
      exact mul_le_mul h₂ (Real.rpow_le_rpow_of_exponent_le h₁
        (by linarith only [ht,hθ])) (by positivity) (by norm_num)
    linarith only [he,hh]
  · linarith only [he,show 0 ≤ N^(ξ/100000) by positivity]
  intro x hx
  have hδ : 0 < N^δ := by positivity
  change 666*(Real.log N/N^δ) ≤ 1 at hg
  rw [← mul_div_assoc,div_le_iff₀ hδ,one_mul] at hg
  have hy : 4*A^332 ≤ Real.exp (N^δ) := by
    have hh : A ≤ N^2 := hA'.trans (by rw [sq];gcongr;linarith only [hn])
    refine (mul_le_mul_of_nonneg_right
      (show 4 ≤ A by linarith only [hn,hA]) (by positivity : 0 ≤ A^332)).trans ?_
    rw [←pow_succ']
    apply (Real.log_le_iff_le_exp (by positivity)).mp
    have hl := Real.log_le_log ha hh
    rw [Real.log_pow] at hl ⊢
    push_cast at hl ⊢
    linarith only [hg,hl]
  have h₂ : 4*N^δ ≤ ρ*x := by
    have h₀ : N^δ*N^δ ≤ x := by rw [←Real.rpow_add hN, show δ+δ = ξ/100000 by unfold δ;ring];exact hx
    have h₃ := (div_le_iff₀ hρ).mp hc
    exact (mul_le_mul_of_nonneg_right h₃ hδ.le).trans (by
      rw [mul_comm (N^δ),mul_assoc]
      exact mul_le_mul_of_nonneg_left h₀ hρ.le)
  unfold frostLoss
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hy (Real.exp_pos _).le) (Real.exp_pos _).le).trans ?_
  rw [←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
  change N^δ+N^δ+_ ≤ _
  linarith only [h₂]

theorem FrostScale.off (h : FrostScale N A ξ ρ θ)
    (ht : -A ≤ t) :
    8192*N*Real.exp (-320*A) ≤ (Real.exp t)^8 := by
  have h₀ := h.large
  have h₁ : (8192:ℝ) ≤ Real.exp A := by linarith only [Real.add_one_le_exp A,h₀,h.low]
  have h₂ : N ≤ Real.exp A := by linarith only [Real.add_one_le_exp A,h.low]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul h₁ h₂ (by linarith only [h₀]) (Real.exp_pos _).le)
    (Real.exp_pos _).le).trans ?_
  rw [←Real.exp_add,←Real.exp_add,←Real.exp_nat_mul,Real.exp_le_exp]
  push_cast
  linarith only [ht,h.low,h₀]


variable {E c : ℝ}
namespace FrostScale

theorem one (h : FrostScale N A ξ ρ θ) : 1 ≤ N := by linarith only [h.large]

theorem tall (h : FrostScale N A ξ ρ θ) : 1 ≤ N^(ξ/100000) :=
  Real.one_le_rpow h.one (by linarith only [h.xi])

theorem price (h : FrostScale N A ξ ρ θ) :
    N^(ξ/512)/4+Real.exp (-320*A) ≤ 2*N^(ξ/512) := by
  have he : Real.exp (-320*A) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith only [h.low,h.large])
  linarith only [he,h.threshold]

theorem small (h : FrostScale N A ξ ρ θ) (he : 0 ≤ E) :
    E*(N^(ξ/512)/4+Real.exp (-320*A)) ≤ E/4096*N^(ξ/256) := by
  have hp := zero_lt_one.trans_le h.one
  have hk : 8192*N^(ξ/512) ≤ N^(ξ/256) :=
    (mul_le_mul_of_nonneg_right h.threshold (by positivity : 0 ≤ N^(ξ/512))).trans_eq
      (by rw [←Real.rpow_add hp]; congr 1;ring)
  linarith only [mul_le_mul_of_nonneg_left h.price he,mul_le_mul_of_nonneg_left hk he]

theorem near (h : FrostScale N A ξ ρ θ) (he : 0 ≤ E)
    (hα : 0 < α) (ha : 128*α*N^(ξ/100000) ≤ 1) (hx : x ≤ N^(ξ/100000)) :
    E*(N^(ξ/512)/4+Real.exp (-320*A)) ≤ E/4096*(N*Real.exp (-(128*α)*x)) := by
  have hu : 8192*N^(ξ/512) ≤ N*Real.exp (-(128*α)*x) := by
    have hh : 8192*N^(ξ/512) ≤ N*Real.exp (-1) := by
      rw [Real.exp_neg,←div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
      linarith only [h.basic]
    refine hh.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (zero_le_one.trans h.one))
    linarith only [mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 128*α),ha]
  linarith only [mul_le_mul_of_nonneg_left h.price he,mul_le_mul_of_nonneg_left hu he]

theorem medium (h : FrostScale N A ξ ρ θ) (he : 0 ≤ E)
    (hα : 0 < α) (ha : 256*α ≤ ρ) (hd : α*D ≤ 1)
    (hx : N^(ξ/100000) ≤ x) (hu : x ≤ D*A) :
    E*(frostLoss A N ξ ρ x+Real.exp (-320*A)) ≤ E/4096*(N*Real.exp (-(128*α)*x)) := by
  have ht := (zero_le_one.trans h.one).trans h.low
  have h₀ : 0 ≤ x := zero_le_one.trans (h.tall.trans hx)
  have h₁ : frostLoss A N ξ ρ x ≤ Real.exp (-(128*α)*x) :=
    (h.loss x hx).trans (Real.exp_le_exp.mpr (by
      linarith only [mul_le_mul_of_nonneg_right ha h₀]))
  have h₂ : Real.exp (-320*A) ≤ Real.exp (-(128*α)*x) := by
    apply Real.exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_right hd ht,mul_le_mul_of_nonneg_left hu hα.le,ht]
  have h₃ := mul_le_mul_of_nonneg_right h.large (Real.exp_pos (-(128*α)*x)).le
  linarith only [mul_le_mul_of_nonneg_left h₁ he,mul_le_mul_of_nonneg_left h₂ he,
    mul_le_mul_of_nonneg_left h₃ he]

theorem outer (h : FrostScale N A ξ ρ θ) (he : 0 ≤ E)
    (hc : 0 < c) (ha : 128*α ≤ c) (hx : 0 ≤ x) :
    E*Real.exp (-320*A)*Real.exp (-(c*x)) ≤ E/4096*N^(ξ/256) ∧
    E*Real.exp (-320*A)*Real.exp (-(c*x)) ≤ E/4096*(N*Real.exp (-(128*α)*x)) := by
  have h₀ : Real.exp (-320*A) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith only [h.low,h.large])
  have h₁ : Real.exp (-(c*x)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith only [mul_nonneg hc.le hx])
  have h₂ : Real.exp (-(c*x)) ≤ Real.exp (-(128*α)*x) :=
    Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right ha hx])
  constructor
  · refine (mul_le_of_le_one_right (mul_nonneg he (Real.exp_pos _).le) h₁).trans
      ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_left ?_) he).trans (h.small he))
    exact div_nonneg (Real.rpow_nonneg (zero_le_one.trans h.one) _) (by norm_num)
  refine (mul_le_mul (mul_le_of_le_one_right he h₀) h₂ (Real.exp_pos _).le he).trans ?_
  linarith only [mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (show 4096 ≤ N by linarith only [h.large])
      (Real.exp_pos (-(128*α)*x)).le) he]

theorem shadow (h : FrostScale N A ξ ρ θ) (he : 0 ≤ E)
    (ha : 256*α ≤ ρ) (hα : 0 < α) (hx : N^(ξ/100000) ≤ x)
    (ht : -A ≤ t) (hC : 2 ≤ C) :
    E*(frostLoss A N ξ ρ x+Real.exp (-320*A)) ≤
      E/4096*(N^C*Real.exp (-(2*α)*(4*x))+(Real.exp t)^8)/N := by
  have h₀ := zero_lt_one.trans_le h.one
  have h₁ : frostLoss A N ξ ρ x ≤ Real.exp (-(2*α)*(4*x)) :=
    (h.loss x hx).trans (Real.exp_le_exp.mpr (by
      linarith only [mul_le_mul_of_nonneg_right
        (show 16*α ≤ ρ by linarith only [ha,hα]) (zero_le_one.trans (h.tall.trans hx))]))
  have h₂ : 4096*N ≤ N^C := by
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le h.one hC)
    rw [Real.rpow_two,sq]
    exact mul_le_mul_of_nonneg_right (by linarith only [h.large]) h₀.le
  have h₃ := mul_le_mul h₂ h₁ (by
    unfold frostLoss
    positivity) (Real.rpow_nonneg h₀.le C)
  have h₄ : 4096*N*Real.exp (-320*A) ≤ (Real.exp t)^8 := by
    linarith only [h.off ht, pow_nonneg (Real.exp_pos t).le 8]
  rw [le_div_iff₀ h₀]
  linarith only [mul_le_mul_of_nonneg_left h₃ he,mul_le_mul_of_nonneg_left h₄ he]

theorem remote (h : FrostScale N A ξ ρ θ) (he : 0 ≤ E) (ht : -A ≤ t) (x : ℝ) :
    E*(2*Real.exp (-320*A)) ≤ E/4096*(N^C*Real.exp x+(Real.exp t)^8)/N := by
  have h₀ := zero_lt_one.trans_le h.one
  rw [le_div_iff₀ h₀]
  linarith only [mul_le_mul_of_nonneg_left (h.off ht) he,
    mul_nonneg he (show 0 ≤ N^C*Real.exp x by positivity)]

end FrostScale


open PAM4D FixedMass MeasureTheory
open Critical.LinearFlow.Meter Critical.Tangent.Even Critical.Tangent.Even.Pieces
open Critical.Shield.Alarm Critical.Shield.Alarm.Mass
open scoped FixedMass NNReal
local instance orbitFrostPriceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {Y : (ℕ → Ω) → UnitTorusOperator}

theorem FrostPrices.motion {hp : 0 < radiusTime t/512}
    (h : FrostPrices W (fun p z => physicalHeatSmoothedKernel hp (Y z) p) A N t D θ ξ ρ c
      (E/radiusTime t))
    (h₀ : FrostScale N A ξ ρ θ)
    (ht : -A ≤ t) (he : 0 ≤ E) (hc : 0 < c)
    (hα : 0 < α) (ha : 128*α*N^(ξ/100000) ≤ 1) (hρ : 256*α ≤ ρ)
    (hd : α*D ≤ 1) (ha' : 128*α ≤ c) (hC : 2 ≤ C) :
    BaseMotion W hp Y (Real.sqrt (radiusTime t)) ((radiusTime t)^2*E) N ξ C α := by
  let w := Real.exp t
  let H := E/radiusTime t
  have hw : 0 < w := Real.exp_pos _
  have hH := div_nonneg he (Alarm.Mass.pos t).le
  have hw' : Real.sqrt (radiusTime t) = w := Real.sqrt_sq hw.le
  have hr : (radiusTime t)^2*E/blockScale w = H/4096 := by
    change (w^2)^2*E/(16*w^2*(4*w)^4) = E/w^2/4096
    field_simp
    ring
  rw [hw']
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro p z
    rw [hr]
    rcases le_total (dist p z) (D*A*w) with hl | hl
    · exact (h.size (p,z) hl).mono (h₀.small hH)
    exact (h.far (p,z) hl).mono (h₀.outer hH hc ha' (by positivity)).1
  · intro p R hR z hz
    rw [hr]
    have h₁ : N^((ξ/4)/16)/4 ≤ R/4/w := by
      rw [le_div_iff₀ hw]
      unfold legLimit at hR
      change _ * w ≤ R at hR
      linarith only [hR]
    have h₂ := h₀.grow.trans h₁
    have h₃ : w ≤ R/4 := (one_le_div hw).mp (h₀.tall.trans h₂)
    have h₄ : 80*A^(θ/2:ℝ)*w ≤ R/4 := (le_div_iff₀ hw).mp (h₀.cover.trans h₁)
    simp only [EntryPrice,twinGap,physicalHeatSmoothedKernel,ContinuousLinearMap.sub_apply,
      inner_sub_right]
    rcases le_total (R/4) (D*A*w) with hu | hu
    · have h₅ : dist p z ≤ R/4 := by rw [dist_comm];linarith only [hz,dist_nonneg (x:=z) (y:=p)]
      have hb := h₀.shadow hH hρ hα h₂ ht hC
      rw [show 4*(R/4/w) = R/w by ring] at hb
      exact (h.shadow (p,z) (R/4) ⟨h₃,hu⟩ h₄ h₅).mono hb
    exact (h.long (p,z) (R/4) hu).mono (h₀.remote (C:=C) hH ht (-(2*α)*(R/w)))
  intro p z
  rw [hr]
  have hpz : 0 ≤ dist p z/w := by positivity
  rcases le_total (D*A*w) (dist p z) with hu | hu
  · exact (h.far (p,z) hu).mono (h₀.outer hH hc ha' hpz).2
  rcases le_total (dist p z/w) (N^(ξ/100000)) with hl | hl
  · exact (h.size (p,z) hu).mono (h₀.near hH hα ha hl)
  have he' : w ≤ dist p z := (one_le_div hw).mp (h₀.tall.trans hl)
  exact (h.band (p,z) hu he').mono (h₀.medium hH hα hρ hd hl
    ((div_le_iff₀ hw).mpr hu))

end Critical.Shield.Method.Vary.Gauge.FlatBoard