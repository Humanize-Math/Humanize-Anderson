import PaperAlignment.EarlierBriefCut

/-! Simultaneous moment controls for the residual in the actual earlier integral. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierBriefRateUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 4400000
set_option Elab.async false
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal

variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces


variable {K₂ Z y : ℝ} {hk : k < endIndex}
local notation "n₀" => (⌊A⌋₊:ℝ)
local notation "idx" => Fin (2*(2*n)+1)
local notation "dep" => largePower θ (chosenPower Z) (2*n)
local notation "which" => candidate θ (chosenPower Z) k
local notation "PT" => UnitTorus × UnitTorus
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)

open Tangent.Match
theorem brief_scale_separation (hi : i ≤ endIndex) (e : s.Shot y)
    (hA : 10 ≤ A) (hZ : 30 ≤ Z) {δ : ℝ} (hd : 0 < δ)
    (hd' : 1/δ+1 ≤ A) (hu : rad i ≤ Real.exp y/(n₀)^Z) :
    (d.site hi).S ≤ δ*(d.point e).S := by
  have ha := (scale_floor hA).1
  have hn := zero_lt_one.trans ha
  have hi' := d.fit.pos hi
  rw [d.site_time,d.point_time]
  have hh : 1/δ ≤ (n₀) := by linarith only [hd',Nat.lt_floor_add_one A]
  have hw : (n₀) ≤ (n₀)^Z := (Real.rpow_one _).symm.trans_le
    (Real.rpow_le_rpow_of_exponent_le ha.le (by linarith only [hZ]))
  have h := (le_div_iff₀' (by positivity)).mp hu
  have h₁ := (mul_le_mul_of_nonneg_right hw hi'.le).trans h
  have h₂ := (mul_le_mul_of_nonneg_right ha.le hi'.le).trans h₁
  rw [one_mul] at h₂
  have h₃ := (mul_le_mul_of_nonneg_right hh hi'.le).trans h₁
  rw [one_div,inv_mul_le_iff₀ hd] at h₃
  rw [sq,sq (Real.exp _),← mul_assoc]
  exact mul_le_mul h₃ h₂ hi'.le (by positivity)

theorem brief_cut_rate (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B M K₂ θ Z : ℝ)
    (n : ℕ) (hZ : 30 ≤ Z) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1/32) (g : BriefRule q hδ) :
    ∀ᶠ N in atTop, ∀ {A C y : ℝ} {s : Gauge W φ m B A} {w : Input}
      (d : Board s w N θ M) {k : ℕ} (hk : k < Tangent.Radii.count N A θ),
      Regime C N θ → d.ThermalReserve 256 →
      Tangent.Radii.radius N A θ k ≤ Real.exp y → Real.exp y ≤ Tangent.Radii.radius N A θ (k+1) →
      (⌊A⌋₊:ℝ)^(largePower θ (chosenPower Z) (2*n)+2) * Tangent.Radii.radius N A θ 0 ≤ Real.exp y →
      ∀ (X : TangentV) {H : ℝ}, TrialBudget s w (Tangent.Radii.radius N A θ 0) X (A^6*H) →
      ∀ (e : s.Shot y), Alarm.Thermal.Slender y →
      ∃ Y : (ℕ → Ω) → ℝ, Bound ν₀ 256 Y (Real.exp (-K₂*A)*H) ∧ ∀ᵐ z ∂ν₀,
        ∀ a : Fin (2*(2*n)+1),
        let i := candidate θ (chosenPower Z) k a
        let hi : i ≤ Tangent.Radii.count N A θ := (candidate_le _).trans hk.le
        ∀ (p : PT), (∀ u ∈ ({p.1,p.2} : Set UnitTorus),
          d.room.self_of_nhds.Vacant z u (A^2*Tangent.Radii.radius N A θ (k+1))
            (100*(Tangent.Radii.radius N A θ i)^2) (level s N θ i) (level s N θ (k+1))) →
        d.BriefCutAt hi e X g (largePower θ (chosenPower Z) (2*n)) p z (Y z) := by
  let f := largePower θ (chosenPower Z) (2*n)*2
  obtain ⟨T,hT⟩ := eventually_atTop.1
    ((true_rates f g.hκ g.hγ g.L (historyExponent m) (K₂+8)).and
      ((brief_omit_cost g f (historyExponent m) (K₂+8)).and
        (Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (4/β^2)))))
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop (10:ℝ),eventually_ge_atTop (1/δ+1),
    eventually_ge_atTop ((2*(2*n)+1:ℕ):ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (100*Real.log 2))]
    with N hn hn' hδ₀ hcount hN A C y s w d k hk hr hres hl hu hs X H hX e t
  have ha := hn'.trans d.fit.low
  obtain ⟨hc,hc',hf⟩ := hT A (hn.trans d.fit.low)
  let I := Fin (2*(2*n)+1)
  let i (a : I) := candidate θ (chosenPower Z) k a
  have hi (a : I) : i a < Tangent.Radii.count N A θ := (candidate_le (p := chosenPower Z) (θ := θ) (k := k) a.val).trans_lt hk
  let b (a : I) := d.site (hi a).le
  let L (a : I) := pulseLoss (d.point e).S (b a).S (g.L*A^2) A g.γ + briefOmit g A f
  have hL (a : I) : 0 ≤ L a := by
    have := (d.point e).positive
    have hb := (b a).positive
    refine add_nonneg ?_ (brief_omit_nn g s.pos.le f)
    unfold pulseLoss
    positivity
  have ht (a : I) := candidate_range d.fit hr hk ha hl hu hs a
  have hq (a : I) := d.point_ratios (hi a).le e ha hZ (ht a).1 (ht a).2.1
  have ha' : (d.point e).S ≤ 1 := by
    rw [d.point_time]
    exact pow_le_one₀ (Real.exp_pos _).le t.1
  choose U hU hU' using fun a : I => d.operator_envelope hres (by decide) (hi a).le X hf
  have hY (a : I) : Bound ν₀ 256 (fun z => L a * ‖U a z‖) (Real.exp (-(K₂+6+1)*A)) := by
    refine ((hU a).norm.scale (L a)).mono ?_
    rw [Real.norm_of_nonneg (hL a)]
    exact strip_sum_cost ha (hc (d.point_time e) ha' (d.restart_floor (hi a).le hN) (hq a).2).2 hc'
  obtain ⟨Y,hY',hY''⟩ := pack_errors (hcount.trans d.fit.low) hY
  refine ⟨_,(hY'.norm.scale (A^6*H)).mono (strip_scale s.pos hX.nn),?_⟩
  have hz₀ (a : I) : ∀ᵐ z ∂ν₀, forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X = 0 →
      d.current (hi a).le (hi a).le X z = 0 := by
    by_cases hv : forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X = 0
    · filter_upwards [d.prior_idle (hi a).le (hi a).le hv] with z h _
      exact h
    exact .of_forall fun _ h => (hv h).elim
  filter_upwards [ae_all_iff.mpr hU',ae_all_iff.mpr hz₀] with z hz hz₀' a j hj p hh
  have hσ := (Shot.factor_pos A (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X).le
  have hrep : d.BriefAt hj e X g f p z
      (pulseLoss (d.point e).S (b a).S (g.L*A^2) A g.γ * ((b a).S*‖d.current hj hj X z‖)) := by
    have hr' := Real.exp_pos y
    have hD := brief_unit_nn g s.pos.le f
    refine ⟨strip_envelope_int _ _ _ _,strip_mass hD hr' g.hκ p,?_⟩
    obtain ⟨_,hl',hu'⟩ := d.shot_between hk hl hu
    have hi' : j ≤ k := candidate_le _
    have h₁ := (d.level_le hk.le hi' hr).trans hl'
    have h₂ := d.brief_scale_separation hj e ha hZ hδ (hδ₀.trans d.fit.low) (ht a).2.1
    obtain ⟨V,hV,hv⟩ := brief_report (g:=g) (d:=d) (hi:=hj) (e:=e) (p:=p) (z:=z)
      (by linarith only [ha]) h₁ (fun u hm => d.point_vacant hj hu hu' (hh u hm)) t h₂ (hq a).2 X hδ'
    refine ⟨V,hV.strip_price hD hr' g.hκ,?_,hv⟩
    · intro u
      have hc : 0 ≤ briefUnit g A f/(Real.exp y)^8 := by positivity
      refine ⟨?_,fun m hm => hV.far hc hr' g.hκ u hm⟩
      simpa only [mul_zero,neg_zero,Real.exp_zero,one_mul] using hV.far hc hr' g.hκ u
        (m₀:=0) (by rw [zero_mul]; exact add_nonneg dist_nonneg dist_nonneg)
  have hcut := hrep.cut hδ' (ht a).1
  by_cases hv : forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X = 0
  · exact hcut.zero (hz₀' a hv) (mul_nonneg hX.nn (norm_nonneg _))
  apply hcut.mono
  rw [←add_mul]
  refine (mul_le_mul_of_nonneg_left (hz a) (hL a)).trans ?_
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left ((hY'' z a).trans (le_abs_self _)) hσ).trans
    (mul_le_mul_of_nonneg_right (hX.scale hv) (abs_nonneg (Y z)))


#print axioms brief_cut_rate
end Board
end Gauge
end Critical.Shield.Method.Vary
end