import Critical.AnnulusFreeRareDouble
import Critical.AnnulusFreeRareTight

noncomputable section
namespace Critical.Tangent.Even.Pieces.Twin
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory
set_option maxHeartbeats 550000
variable {E : Type*} [NormedAddCommGroup E]
    {α : Type} {m : MeasurableSpace α} [m₀ : MeasurableSpace α]
    {μ : Measure α} {hm : m ≤ m₀}
    {X : α → E} {r D T : ℝ} {S : Set α}

private theorem dual_squared {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {F : Ω → α} (hf : MeasurePreserving F ν μ)
    (hs : MeasurableSet S) (hp : μ.real Sᶜ ≤ Real.exp (-256*T))
    {Z : Ω → E} (hz : Bound ν 256 Z D) :
    Bound ν 2 ((F ⁻¹' Sᶜ).indicator Z) (D * Real.exp (-T)) := by
  have he : ν.real (F ⁻¹' Sᶜ) ≤ Real.exp (-256*T) := by
    unfold Measure.real
    rw [← Measure.map_apply hf.measurable hs.compl,hf.map_eq]
    exact hp
  exact ((hz.short _ he).indicator (hf.measurable hs.compl)).limit (by decide : 2 ≤ 128)

theorem second_refresh [StandardBorelSpace α] [IsProbabilityMeasure μ]
    (hx : Bound μ 256 X D) (hs : MeasurableSet S)
    (hp : μ.real Sᶜ ≤ Real.exp (-256*T))
    (hcost : (D+D)*Real.exp (-T) ≤ r)
    (h : Capped ((law μ hm).restrict (S ×ˢ S)) 2 (fun v => X v.1 - X v.2) r) :
    Bound (law μ hm) 2 (fun v => X v.1 - X v.2) (r+(r+r)) := by
  have hf := first μ hm
  have hs' := second μ hm
  have hD := (hx.lift _ hf).sub (hx.lift _ hs') (by decide)
  have hc := (h.bound (hD.measured.mono_measure Measure.restrict_le_self)).indicator (hs.prod hs)
  have h₁ := dual_squared hf hs hp hD
  have h₂ := dual_squared hs' hs hp hD
  refine (((hc.capped.split (h₁.norm.add h₂.norm (by decide)).capped (by decide) ?_).mono
    (add_le_add le_rfl (add_le_add hcost hcost))).bound hD.measured)
  · filter_upwards with z
    simp only [Set.indicator,mem_prod,mem_preimage,mem_compl_iff]
    by_cases h₁ : z.1 ∈ S <;> by_cases h₂ : z.2 ∈ S <;>
      simp [h₁,h₂,Real.norm_of_nonneg,add_nonneg,norm_nonneg]
    exact (le_add_of_nonneg_right (norm_nonneg (X z.1 - X z.2))).trans (le_abs_self _)

theorem projection_second [StandardBorelSpace α] [IsProbabilityMeasure μ]
    {F : α → ℝ} {a : ℝ} (hm : m ≤ m₀)
    (hi : Integrable F μ) (hx : Bound μ 256 (fun z => F z + a) D)
    (hs : MeasurableSet S) (hp : μ.real Sᶜ ≤ Real.exp (-256*T))
    (hcost : (D+D)*Real.exp (-T) ≤ r)
    (h : Capped ((law μ hm).restrict (S ×ˢ S)) 2 (fun v => F v.1 - F v.2) r) :
    Bound μ 2 (fun z => F z - (μ[F|m]) z) (3*r) := by
  let Y := fun z => F z + a
  have hd : Capped ((law μ hm).restrict (S ×ˢ S)) 2 (fun v => Y v.1 - Y v.2) r := by
    simpa only [Y,add_sub_add_right_eq_sub] using h
  have hs' := second_refresh hx hs hp hcost hd
  simp only [add_sub_add_right_eq_sub] at hs'
  exact (residual hs' (by decide) hi).mono (by linarith)

end Critical.Tangent.Even.Pieces.Twin

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFreeRareSmallFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical


open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}


open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData


open Tangent.Match


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H : ℝ} {X : TangentV}


open scoped ENNReal



local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus


variable {k : ℕ}


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)




open Even.Pieces
local notation "D₀" => Directions (endLevel+1)
local notation "ord" => Tangent.Radii.order N A θ j
local notation "lag" => lattice N A θ (j+1)
local notation "L₁" => annulus N θ
local notation "C₁" => FreeSum.Cell (ord)

local instance annulusFreeRareSmallSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annulusFreeRareSmallBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical


open Metric

open Even FreeSum

local notation "ℓ₀" => M*Real.log N






private theorem twice_clipped_price {a V : ℝ}
    (hn : 64 ≤ N) (hh : 0 ≤ H) (hV : 0 ≤ V) (hv : V ≤ H)
    (_ha : 0 ≤ a) (hu : a ≤ N) :
    let B := 2*a*(V+reserve N H/2)
    B*((N^256)⁻¹)^(1/(2:ℝ)-1/128) ≤ N^(-63:ℝ)*H := by
  intro B
  have hN : 1 ≤ N := by linarith only [hn]
  have hp := zero_lt_one.trans_le hN
  have hr : reserve N H ≤ H := by
    unfold reserve
    rw [←Real.rpow_add hp]
    have h₁ := Real.rpow_le_one_of_one_le_of_nonpos hN (by norm_num : (1/5000:ℝ)+ -1/8 ≤ 0)
    linarith only [hh,mul_le_mul_of_nonneg_right h₁ hh]
  have hb : B ≤ N^(2:ℝ)*H := by
    have hc : 0 ≤ reserve N H := by unfold reserve; positivity
    unfold B
    calc
      _ ≤ 2*N*(H+H/2) := by gcongr
      _ ≤ N^(2:ℝ)*H := by
        rw [Real.rpow_two]
        have h₁ := mul_le_mul_of_nonneg_right hn (mul_nonneg hp.le hh)
        linarith only [h₁,mul_nonneg hp.le hh]
  have hx : ((N^256)⁻¹)^(1/(2:ℝ)-1/128) = N^(-126:ℝ) := by
    rw [←Real.rpow_natCast (x:=N) 256,←Real.rpow_neg hp.le,←Real.rpow_mul hp.le]
    norm_num
  rw [hx]
  refine (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ N^(-126:ℝ))).trans ?_
  rw [mul_right_comm,←Real.rpow_add hp]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hN (by norm_num)) hh

private theorem terminal_tight_cost (hn : 64 ≤ N) (hh : 0 ≤ H) :
    3*(N^(-63:ℝ)*H)+((N^(-63:ℝ)*H+N^(-63:ℝ)*H)+(N^(-63:ℝ)*H+N^(-63:ℝ)*H)) ≤
      N^(-62:ℝ)*H := by
  have hN : 0 < N := by linarith
  rw [show (-62:ℝ) = 1+(-63:ℝ) by norm_num,Real.rpow_add hN,Real.rpow_one]
  have hu : 0 ≤ N^(-63:ℝ)*H := by positivity
  linarith only [hu,mul_le_mul_of_nonneg_right hn hu]

theorem near_projection (hj : j < endIndex) (t : UnitTorus) (i : C₁)
    (hb : d.RowBudget) (hm : d.Retention) (hs : d.SafeCost)
    (hh : d.Higher X 256 H (historyExponent m+52))
    (hf : ‖forward (r₀) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H)
    (hn : 64 ≤ N) (hq : Shortage N θ M)
    (ht : θ ≤ 1/100000000) (hlarge : 4*N^260 ≤ Real.exp N)
    (hp : (ν₀).real d.goodᶜ ≤ Real.exp (-256*((historyExponent m+62)*A)))
    (hw : d.TightPair hj X t i (N^(-63:ℝ)*H))
    (hv : d.tight_test hj X t i) (hD₀ : (load₀).D j X ≤ H) :
    Bound ν₀ 2 (fun z => d.centeredMeasurement hj X t i z -
      Shot.factor A (r₀) w.2.1.2.1 X * d.rowValue hj X t i z) (N^(-62:ℝ)*H) := by
  let G := d.uncutRead hj X t i
  let c := Shot.factor A (r₀) w.2.1.2.1 X
  have hc : 0 < c := Shot.factor_pos _ _ _ _
  let Y := d.fullRead hj X t i
  let F := (d.walk X (j+1) j).read (tile t i)
  have hF : Measurable F :=
    (d.walk X (j+1) j).measured.comp (measurable_const.prodMk measurable_id)
  have hh' := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hf) (Real.exp_pos _)
  have hsmall : cellPrice N M ≤ N := by
    refine le_trans (b:=allowance N θ)
      (by linarith only [hq.cash,show 0 ≤ cellPrice N M by unfold cellPrice; positivity]) ?_
    unfold allowance
    exact (Real.rpow_le_rpow_of_exponent_le hq.large
      (by linarith only [ht] : θ/128 ≤ 1)).trans_eq (Real.rpow_one _)
  obtain ⟨D,hY,hD⟩ := d.fullRead_tight hj t i hb hm hh hf hn hlarge hsmall
  have hD' := hD.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le hq.large (by norm_num : (-64:ℝ) ≤ -63)) hh')
  have hX := d.live_uncut hj t i hm hs hh hf hn hh'
  let S := (h₀).safe (level s N θ j)
  have hS : MeasurableSet S := (h₀).safe_meas (s.scheduled d.fit d.small hj.le).bound
  have hS' := (measureReal_mono (Set.compl_subset_compl.mpr (d.safe j hj))).trans hp
  have hi := d.row_direction_zero hj.le X hb (d.cellProbe hj t i)
  have h₁ : Bound ν₀ 2 (fun z => d.centeredMeasurement hj X t i z - G z)
      (3*(N^(-63:ℝ)*H)) := by
    refine Twin.projection_second (a:=-d.cellProbe hj t i (d.centeringShift hj X))
      (d.localRead_le hj t i) hi.1 ?_ hS hS' hD' ?_
    · simpa only [fullRead,sub_eq_add_neg,centeredMeasurement] using hY
    refine Capped.major hw ?_
    filter_upwards [ae_restrict_mem (hS.prod hS)] with z hz
    unfold centeredMeasurement
    rw [d.row_direction_at hj.le X z.1 hz.1,
      d.row_direction_at hj.le X z.2 hz.2,←map_sub,sub_sub_sub_cancel_right]
  have hF' : F =ᵐ[ν₀] d.good.indicator (fun z => Shot.trim A (Y z/c)) := by
    filter_upwards [d.row_formula (k:=j+1) hj X (Nat.lt_succ_self j)] with z hz
    unfold F
    rw [hz]
    by_cases hz' : z ∈ d.good
    · rw [Set.indicator_of_mem hz',Set.indicator_of_mem hz']
      simp only [Y,c,d.fullRead_good hj X t i hz']
    rw [Set.indicator_of_not_mem hz',Set.indicator_of_not_mem hz']
  obtain ⟨U,hU,hτ,hu⟩ := hv
  have hclip := Shot.clipped_second hY d.measured hp
    ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hY.pos)
      (Real.exp_pos _).le).trans hD') hF hF' hc
      (hX.mono_measure (Measure.restrict_mono (d.safe j hj) le_rfl)) hU hτ
      (fun z hz => by rw [d.fullRead_good hj X t i hz]; exact hu z hz)
  have hfi : Integrable F (ν₀) :=
    (integrable_const (Real.exp (10*A))).mono' hF.aestronglyMeasurable
      (.of_forall fun z => by simpa only [Real.norm_eq_abs] using
        (d.walk X (j+1) j).bound (tile t i) z)
  have htight := twice_clipped_price hn hh' (d.reading_nonnegative X j hj.le).1 hD₀
    (show 0 ≤ cellPrice N M by unfold cellPrice; positivity) hsmall
  have h₂ : Bound ν₀ 2 (fun z => G z - c*d.rowValue hj X t i z)
      ((N^(-63:ℝ)*H+N^(-63:ℝ)*H)+(N^(-63:ℝ)*H+N^(-63:ℝ)*H)) :=
    Twin.projected_clipping (d.localRead_le hj t i)
      (by decide : (2:ℕ) ≠ 0) (d.row_conditional hj X t i) hi.1 hi.2 hfi
      (d:=d.cellProbe hj t i (d.centeringShift hj X)) (hclip.mono (add_le_add htight le_rfl))
  have hs' := (h₁.add h₂ (by decide)).mono (terminal_tight_cost hn hh')
  simpa only [sub_add_sub_cancel,c] using hs'

end Board
end Gauge
end Critical.Shield.Method.Vary
