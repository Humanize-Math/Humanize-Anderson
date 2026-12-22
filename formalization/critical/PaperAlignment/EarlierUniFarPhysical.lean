import PaperAlignment.EarlierUniBudget
import PaperAlignment.EarlierUniFarCommon

/-! Uniform physical estimates for the complete signed transport kernel at a common earlier boundary. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierUniFarPhysicalUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 5600000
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


open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {y : ℝ} (e : s.Shot y)


open Shot
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)

open Alarm.OffBall Alarm.Selection

theorem uni_far_physical_restarts {ρ : ℕ} (hρ : ρ ≠ 0) (K₂ : ℝ) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (hβ : β ≤ 1/100000000) {H₀ : ℝ} (hH₀ : 0 ≤ H₀) :
    ∀ᶠ B in atTop, ∀ (q : Plan β) (m : Method q.setup) {K u : ℝ},
      SensorSetup W φ m B K u → Alarm.Family m → 103 < m.H → q.δ ≤ β → 2*K₂ ≤ historyExponent m →
      ∃ (a : EarlierDrift) (G L C₀ δ₀ : ℝ), 1 ≤ G ∧ 1 ≤ L ∧ 0 < C₀ ∧ 0 < δ₀ ∧
      ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ n : ℕ, ∀ θ M Z : ℝ, 30 ≤ Z →
      ∀ {σ : ℝ} (hσ : 0 < σ) (uσ : σ ≤ 1/100) (g : BriefRule q hσ),
      let f := largePower θ (chosenPower Z) (2*n)
      ∀ᶠ N in atTop, ∀ {A C : ℝ} {x₀ : State} {s : Gauge W φ m B A}
        (d : Board s (-A,x₀,0) N θ M), Regime C N θ → Trajectory.Body.Safe β (2*J) A x₀ →
        Through (s.sample x₀) P (-β*A) (2*R) →
        d.good ⊆ d.room.self_of_nhds.safe (level s N θ (Tangent.Radii.count N A θ)) →
        ∃ D D' : Set (ℕ → Ω),
          MeasurableSet D ∧ (ν₀).real D ≤ 2*Real.exp (-H₀*A) ∧
          MeasurableSet D' ∧ (ν₀).real D' ≤ 3*Real.exp (-(5*(plateDepth (frozenExponent q m.H K)).val)*A) ∧
          ∀ {k : ℕ} (hk : k < Tangent.Radii.count N A θ) (y : ℝ),
          Tangent.Radii.radius N A θ k ≤ Real.exp y → Real.exp y ≤ Tangent.Radii.radius N A θ (k+1) →
          (⌊A⌋₊:ℝ)^(f+2) * Tangent.Radii.radius N A θ 0 ≤ Real.exp y →
          ∃ e : s.Shot y, ∀ {a₁ b₁ : ℝ}, |a₁| ≤ A → |b₁| ≤ A → ∀ x : TangentV,
            let X := Tangent.Match.trial a₁ b₁ x₀.2.1 x
            let H := trialInput x₀.2.1 (⌊A⌋₊:ℝ) x
            ∃ E₀ E₁ E₂ Y₀ Y₁ Y₂ : (ℕ → Ω) → ℝ,
              Bound ν₀ ρ E₀ (Real.exp (-K₂*A)*H) ∧ Bound ν₀ ρ E₁ (Real.exp (-K₂*A)*H) ∧
              Bound ν₀ ρ E₂ (Real.exp (-K₂*A)*H) ∧ Bound ν₀ ρ Y₀ (Real.exp (-K₂*A)*H) ∧
              Bound ν₀ ρ Y₁ (Real.exp (-K₂*A)*H) ∧ Bound ν₀ ρ Y₂ (Real.exp (-K₂*A)*H) ∧
              d.UniFarCommon hk e X uσ g a n Z δ₀ (focusGrowth q.setup.M G L C₀ n) D D' E₀ E₁ E₂ Y₀ Y₁ Y₂ := by
  filter_upwards [sample_history W φ hβ hH₀,eventually_gt_atTop (0:ℝ)] with B hsel hb
  intro q m K u hs family hh hd hK
  have hT := FixedMass.talenti_sharp_sobolev_four
  obtain ⟨J₀,C₀,δ₀,L₀,κ₀,γ₀,hJ₀,hC₀,hδ₀,hL₀,hκ₀,hγ₀,ht⟩ :=
    Room.brief_score_bulk W φ m B family
  let a : EarlierDrift := ⟨L₀,κ₀,γ₀,1,hL₀,hκ₀,hγ₀,zero_lt_one⟩
  obtain ⟨G,L,hG,hL,hp⟩ := hs.brief_rate_diagonal hb family hT hh hd hβ
  refine ⟨a,G,L,C₀,δ₀,hG,hL,hC₀,hδ₀,?_⟩
  filter_upwards [hp,eventually_gt_atTop (0:ℝ)] with R hp hR
  filter_upwards [hp] with J hp
  obtain ⟨n,hc⟩ := hsel q m family hh hd (11*R) (2*J)
  refine ⟨n,?_⟩
  intro θ M Z hZ σ hσ uσ g f
  obtain ⟨T,hT⟩ := eventually_atTop.1 ((hc (historyDepth θ (chosenPower Z) (2*n))).and ht)
  let a' : EarlierDrift := ⟨g.L,g.κ,g.γ,1,g.hL,g.hκ,g.hγ,zero_lt_one⟩
  have hprice₀ := brief_local_costs (by omega : 2*ρ ≠ 0) W φ m B M K₂ θ Z n g.hκ
    ((stripPulse g.hκ*g.L)^2) (sq_nonneg _) (f*2*7+6) σ
  have hprice₁ := brief_local_costs (by omega : 2*ρ ≠ 0) W φ m B M K₂ θ Z n a.hκ
    (stripWarmFactor a.hκ a.L (Real.exp (2*a.κ))) (strip_warm_factor_nn _ _ (Real.exp_pos _).le) (f*2*9+42) σ
  have hprice₂ := brief_dual_order (by omega : 2*ρ ≠ 0) W φ m B M K₂ θ Z n hZ a'
  filter_upwards [hprice₀,hprice₁,hprice₂,eventually_ge_atTop (1/σ+1),hp,eventually_ge_atTop T,eventually_ge_atTop (10:ℝ),eventually_ge_atTop (1/J₀),
    eventually_ge_atTop ((1200:ℝ)^(2*n)),earlier_physical_probe_states W φ m B,
    brief_point_changes hσ W φ m B,uni_warm_errors hρ W φ m B M K₂ θ Z hK n hZ a hδ₀,
    uni_warm_mist hσ uσ hρ W φ m B M K₂ θ Z n,
    brief_cut_order (by omega : 2*ρ ≠ 0) W φ m B M K₂ θ Z n hZ hσ (uσ.trans (by norm_num)) g,
    reserve_even (by omega : 0 < ρ) W φ m B hh,eventually_ge_atTop (800:ℝ)]
    with N hprice₀ hprice₁ hprice₂ hσN hp hN hn hj hn' hstates hchanges hcost hmist hprev hres hN'
  intro A C x₀ s d hr hx hrun hs₀
  obtain ⟨hf,ht⟩ := hT A (hN.trans d.fit.low)
  obtain ⟨D,hD,hP,hF⟩ := hf d.room.self_of_nhds (neg_neg A) hx (earlier_board_cap hR hrun)
  obtain ⟨D',F,hD',hP',hW⟩ := hp d hr hx hrun
  have ha := hn.trans d.fit.low
  have hw : A/2 ≤ - -A := (half_le_self s.pos.le).trans_eq (neg_neg A).symm
  obtain ⟨hw₀,hg,hq⟩ := d.earlier_board_strength hx
  have hv : ‖x₀.2.1‖ ≤ 1 := by
    have hsqrt : 8 ≤ Real.sqrt A := (Real.le_sqrt (by norm_num) s.pos.le).mpr
      (by norm_num; linarith only [s.large])
    rw [Real.norm_of_nonneg hg.le]
    have hh : x₀.2.1 * Real.sqrt A ≤ 8 :=
      hx.strength.2.trans (by linarith only [Real.pi_le_four])
    exact le_of_mul_le_mul_right (by rw [one_mul]; exact hh.trans hsqrt) (Real.sqrt_pos.mpr s.pos)
  have hres' : d.ThermalReserve (2*ρ) := hres d hw hv
  refine ⟨D,D',hD,hP,hD',hP',?_⟩
  intro k hk y hl hu hcut
  let e := (d.shot_between hk hl hu).1
  refine ⟨e,?_⟩
  intro a₁ b₁ ha₁ hb₁ x X H
  have hX := d.trial_budget_floor hw₀ hr hg hq ha₁ hb₁
    (scale_floor ha).1.le (Nat.floor_le s.pos.le) x
  have hsl : Alarm.Thermal.Slender y := by
    have hu : y ≤ -8 := ((Real.le_log_iff_exp_le (d.fit.pos hk)).mpr hu).trans
      ((d.radius_upper hk).trans (by linarith only [hN',d.fit.low]))
    refine ⟨Real.exp_le_one_iff.mpr (hu.trans (by norm_num)),?_⟩
    have hh : 2*Real.pi ≤ Real.exp (-y) :=
      le_trans (by linarith only [hu,Real.pi_le_four]) (Real.add_one_le_exp _)
    rw [Real.exp_neg] at hh
    exact (mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le).trans_eq (inv_mul_cancel₀ (Real.exp_pos _).ne')
  obtain ⟨E₀,hE₀,h₀'⟩ := hprev d hk hr hres' hl hu hcut X hX e hsl
  obtain ⟨E₁,hE₁,h₁⟩ := hcost d hk hr hres' (neg_neg A) hl hu hcut X hX e hsl
  obtain ⟨E₂,hE₂,h₂⟩ := hmist d hk hr hres' (neg_neg A) hl hu X hX e
  have hJ' := (div_le_iff₀' hJ₀).mp ((hj.trans d.fit.low).trans (scale_floor ha).2)
  obtain ⟨Y₀,hy₀,hv₀⟩ := hprice₀ d hk hres' X hX
  obtain ⟨Y₁,hy₁,hv₁⟩ := hprice₁ d hk hres' X hX
  obtain ⟨Y₂,hy₂,hv₂⟩ := hprice₂ d hk hr hres' hl hu hcut X hX e hsl
  exact ⟨E₀,E₁,E₂,Y₀,Y₁,Y₂,hE₀.limit (by omega : ρ ≤ 2*ρ),hE₁,hE₂,
    hy₀.limit (by omega : ρ ≤ 2*ρ),hy₁.limit (by omega : ρ ≤ 2*ρ),hy₂.limit (by omega : ρ ≤ 2*ρ),
    d.uni_far_common e hk X uσ ha (hσN.trans d.fit.low) (hn'.trans d.fit.low) hZ hr hl hu hcut hJ' hsl hδ₀
      (zero_le_one.trans hG) (zero_le_one.trans hL) hs₀ hF (hW hk hl hu e) (ht d.room.self_of_nhds)
      (hstates d hk hr hw hl hu e X) (hchanges d hk hr hw hl hu e X) h₀' h₁ h₂ hv₀ hv₁ hv₂⟩




end Board
end Gauge
end Critical.Shield.Method.Vary
end