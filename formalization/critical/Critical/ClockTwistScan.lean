import Critical.ClockTwistError

/-! The deterministic quadrature error fits the pair error budget. -/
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




theorem twist_price {M b ω C l u : ℝ} (hn : 1 ≤ N) (hm : N ≤ M)
    (hc : 1000000 ≤ N^(1/16:ℝ)) (hε : 100000000000000000*tiny N ≤ 1/2)
    (hω : 0 < ω) (hC : 1 ≤ C) (hb : |b| ≤ tiny M^490) :
    1000000000000*|b| *M⁻¹ ≤ pairPrice N C ω l u t ∧
    40*pairPrice N C ω l u t ≤ thirdPrice N C ω l u t := by
  have hp := zero_lt_one.trans_le hn
  have hp' := hp.trans_le hm
  obtain ⟨he,hf⟩ := floor_bounds hc (show N = (N^(1/16:ℝ))^16 by
    rw [← Real.rpow_mul_natCast hp.le]; norm_num)
  have ht := tiny_pos hp
  have hh : |b| *M⁻¹ ≤ tiny N^737 := by
    rw [← tiny_512 hp']
    refine (mul_le_mul_of_nonneg_right hb (pow_nonneg (tiny_pos hp').le _)).trans ?_
    rw [← pow_add]
    refine (pow_le_pow_left₀ (tiny_pos hp').le (Real.rpow_le_rpow_of_nonpos hp hm (by norm_num)) _).trans ?_
    exact pow_le_pow_of_le_one ht.le (tiny_small hn) (by decide)
  have h₀ := le_mul_of_one_le_left (pow_nonneg ht.le 736) hC
  have h₁ : 0 ≤ C*ω*Real.exp (-ω*(t-l)) := by positivity
  have h₂ : 0 ≤ C*ω*Real.exp (-ω*(u-t)) := by positivity
  unfold pairPrice thirdPrice Stable.weight
  rw [← he]
  constructor
  · linarith only [h₀,h₁,h₂,hh,mul_le_mul_of_nonneg_right hε (pow_nonneg ht.le 736),pow_nonneg ht.le 736]
  · linarith only [mul_le_mul_of_nonneg_left hf (zero_le_one.trans hC)]

structure TreeTerms (r : b.Retained) (G : KineticMatrix) (j : ℕ) (t A H : ℝ) : Prop where
  three : Triple.Trees r G j t A
  four : ThirdSize G t (boxError r G j t) H

def TreeSources {C D K δ : ℝ} {G : KineticMatrix} (p : Trim r G κ C D N K δ) : Prop :=
  p.u ≤ r.logRadius (r.k+1) ∧ 2*δ*Real.log N ≤ p.ω*(p.l-r.logRadius 0) ∧
  ∀ j ≤ r.k, ∀ t ∈ Ioo (r.logRadius j) (r.logRadius (j+1)), t < p.u →
    TreeTerms r G j t (pairPrice N C p.ω p.l p.u t) (thirdPrice N C p.ω p.l p.u t)

theorem PeelControl.trees (h : PeelControl W φ q m L B J rates e)
    (hb : 0 < B) (d : Family m) :
    ∀ᶠ N in atTop, ∀ b : Visit (law P : Measure (Space Ω)) scope,
      N ≤ b.p.i.length → ObservedRecord W φ q m L B J rates b.p b.j →
      ∀ {C D K δ : ℝ} {G : KineticMatrix} {r : b.Retained} (p : Trim r G κ C D N K δ),
        b.p.a.ω = matrixSymbol G → (∀ i j, G i j = G j i) → matrixCube G (1/32) →
        TreeSources p → SlotSources p := by
  obtain ⟨X,hX⟩ := eventually_atTop.mp ((h.linear_small (scope:=scope) hb d).and
    (balance_clock (scope:=scope) (W:=W) (φ:=φ) (L:=L+1) (B:=B) q.setup.beta))
  have hc := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/16)).eventually
    (eventually_ge_atTop (1000000:ℝ))
  filter_upwards [h.profile_uniform (scope:=scope) hb d,hc,tiny_margins 100000000000000000,
    eventually_ge_atTop X,eventually_ge_atTop (128:ℝ)] with N hp hc hε hX' hN
  intro b hl hv C D K δ G r p ha hs hG hf
  have ho := hv.1.origin
  obtain ⟨hsmall,hclock⟩ := hX _ (hX'.trans hl)
  have hg := abs_le.mp (TwoLoop.Return.det_control (by norm_num) le_rfl hG)
  have hjac : 1/2 ≤ Real.sqrt G.det := by linarith only [hg]
  refine ⟨hf.1,hf.2.1,?_⟩
  intro j hj t ht htu
  have hx := Ioo_subset_Icc_self ht
  have hi := r.inputs ho hj hx
  have hsta := r.stationary ho d.moving hj hx
  have hpos : 0 < r.profile j t := lt_of_lt_of_le (by have := b.p.i.length_pos; positivity)
    (hp b hl hv r j hj t hx).1
  have hR : TwoLoop.Quadrature.Rule G (radiusTime t) b.p.i.length⁻¹ :=
    ⟨p.jacobian,hG,hs,Mass.pos t,inv_pos.mpr b.p.i.length_pos,
     by rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) (hN.trans hl),
     ((hclock b rfl ho r).2 j hj t hx).1⟩
  have h₀ := (hsmall b rfl hv r j hj t ht p.cube hjac).b
  obtain ⟨h₁,h₂⟩ := twist_price (l:=p.l) (u:=p.u) (t:=t) (by linarith only [hN])
    hl hc hε p.rate p.unit h₀
  obtain ⟨h₃,h₄⟩ := hf.2.2 _ hj t ht htu
  have hpoint := Triple.scalar hi hsta ha hpos hR h₁ h₃
  have hang := Triple.angle hi hsta ha hpos hR h₁ h₃
  have hmix := Triple.diagonal_cost hi hsta ha hpos hR h₁ h₃
  have hA := (abs_nonneg _).trans (hpoint 0)
  refine ⟨fun k => ⟨(hpoint k).trans ?_,fun i l => (hang k i l).trans ?_⟩,
    fun k => (hpoint k).trans ?_,fun k => (hmix k).trans ?_,h₄⟩ <;> linarith only [hA,h₂]

end Critical.Shield.Method
