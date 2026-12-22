import Critical.ClockLinearFirst

/-! The second pass recovers the linear cubic source from the two genuinely nonlinear ones. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology ShortTest ShortAt Set
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 260000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm.Mass Alarm.Mass.Force
open OffBall.Source.Scan

variable {scope : Course (Space Ω) m → Prop}

variable {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
local notation "μ₀" => (law P : Measure (Space Ω))

open TwoLoop.Physical.Character
variable {b : Visit (law P : Measure (Space Ω)) scope}

variable {r : b.Retained} {j : ℕ} {t : ℝ}


open TwoLoop.Physical TwoLoop.Quadrature TwoLoop.Return.Difference

variable {N δ : ℝ}




open WickPrefix



theorem PeelControl.joint_sources (h : PeelControl W φ q m L B J rates e) (hb : 0 < B)
    (d : Family m) (hδ : 0 < δ) :
    ∀ᶠ N in atTop, ∀ b : Visit (law P : Measure (Space Ω)) scope,
      N ≤ b.p.i.length → b.p.i.length ≤ 2*N →
      ObservedRecord W φ q m L B J rates b.p b.j →
      ∀ {C D K : ℝ} {G : KineticMatrix} {r : b.Retained} (p : Trim r G κ C D N K δ),
        256 ≤ C → 2*(|rates.L| *(2*Real.pi)^2) ≤ C → capAmount rates φ β J ≤ C/2*p.ω →
        b.p.a.ω = matrixSymbol G → (∀ i j, G i j = G j i) → matrixCube G (1/32) → p.ω ≤ 1 →
        JointSources p → LocalSources p := by
  obtain ⟨X,hX⟩ := eventually_atTop.mp
    ((h.mean_contraction (scope:=scope) hb d).and ((h.pinned_mass (scope:=scope) hb d).and
      (balance_clock (scope:=scope) (W:=W) (φ:=φ) (L:=L+1) (B:=B) q.setup.beta)))
  have hh := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/16)).eventually
    (eventually_ge_atTop (1000000:ℝ))
  filter_upwards [h.linear_first (scope:=scope) hb d hδ,h.quartic_sources (scope:=scope) hb d hδ,
    hh,eventually_ge_atTop X,eventually_ge_atTop (128:ℝ)] with N hp hq hc hX' hN
  intro b hl hu hv C D K G r p hC hk hcap ha hs hG hw hf
  have hn : 1 ≤ N := by linarith only [hN]
  have hN' := zero_lt_one.trans_le hn
  have hω : 1 ≤ C*p.ω := by
    unfold capAmount at hcap
    linarith only [hcap,abs_nonneg (rates.height φ β J)]
  have he : r.logRadius 0 ≤ p.l := by
    have hu := mul_nonneg (mul_nonneg zero_le_two p.power.le) (Real.log_nonneg hn)
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (hu.trans hf.2.1) p.rate)
  obtain ⟨hm,hk₀,hr⟩ := hX _ (hX'.trans hl)
  have ho := hv.1.origin
  apply hq b hl hu hv p hC hk hcap ha hs hG hw
  refine ⟨hf.1,hf.2.1,?_⟩
  intro j hj t ht htu
  have hx := Ioo_subset_Icc_self ht
  obtain ⟨h₁,h₂,h₃⟩ := hf.2.2 _ hj t ht htu
  refine ⟨h₁,h₂,h₃,Coefficient.Fine.linear (z:=tiny N) ?_⟩
  obtain ⟨hsmall,hvalid,hpos,h₀⟩ := hp b hl hu hv p hC hk hcap hs hG hw hf _ hj t ht htu
  obtain ⟨hfloor,hreserve⟩ := Coefficient.floor_cost hN' hl hc hC p.rate hw hω he
    ((r.before hj).trans hx.1) htu.le
  let R := Quartic.reserve b.p.i.length (r.logRadius 0) p.u t
  let Y := thirdPrice N C p.ω p.l p.u t
  have hR : 0 ≤ R := by
    have := tiny_pos b.p.i.length_pos
    unfold R Quartic.reserve
    positivity
  have hY : 0 ≤ Y := (mul_nonneg (by norm_num) hR).trans hreserve
  have h₄ := hm b rfl hv ha hs hG r hf.1 _ hj t hx htu.le
  have h₅ := hk₀ b rfl hv ha hs hG r hf.1 _ hj t hx htu.le
  obtain ⟨hr₁,hr₂⟩ := (hr b rfl ho r).2 _ hj t hx
  have hM := b.p.i.length_pos
  have hM' := hN.trans hl
  have hr₃ : b.p.i.length⁻¹ ≤ 1/128 := by rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) hM'
  have hru : TwoLoop.Quadrature.Rule G (radiusTime t) b.p.i.length⁻¹ :=
    ⟨p.jacobian,hG,hs,Mass.pos t,by positivity,hr₃,hr₁⟩
  have hd : b.p.i.length⁻¹ ≤ tiny N^200 := by
    rw [← one_div]
    refine (one_div_le_one_div_of_le hN' hl).trans ?_
    rw [one_div,← tiny_512 hN']
    exact pow_le_pow_of_le_one hsmall.positive.le (tiny_small hn) (by decide)
  obtain ⟨hmain,hint⟩ := hsmall.gain hY h₀ hvalid hx ha hpos hru hr₂ hd
  have hm' : |Pin.bulk r G j t| ≤ 2*R := by unfold R Quartic.reserve; linarith only [h₅]
  have h₆ := loop_rate (r.inputs ho hj hx) (r.stationary ho d.moving hj hx) hvalid ht hpos
  have h₇ := Coefficient.loop_identity p.jacobian hpos h₆ (variance_source ho hj hx)
  change 100000000*R ≤ Y at hreserve
  refine ⟨hsmall,hY,hfloor,hmain,hint,?_,?_,h₇,ha⟩
  · change |Pin.bulk r G j t| ≤ 2*(Y/100000)
    linarith only [hm',hreserve,hR]
  · intro k
    have h₈ := Coefficient.thermal p.cube (hr₂.trans (hr₃.trans (by norm_num))) hR h₄ k
    change |_ * _| ≤ 126*(Y/100000)
    linarith only [h₈,hreserve,hR]

end Critical.Shield.Method
