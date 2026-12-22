import Critical.AnnulusFreeSharpJet
import Critical.AnnulusEvenWalk

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularPaidHigherFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 120000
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



theorem idle_charge (hv : forward (r₀) w.2.1.2.1 X = 0)
    (hk : k ≤ endIndex) (l : ℕ) (hl : l ≤ s.grid.k) :
    Even.Capped ν₀ 256 (d.U hk X l) 0 := by
  let V (l : ℕ) := (Room.motionBudget s:ℝ)*‖(h₀).combined (coord (endLevel+1)) l‖
  let R := ∑ l ∈ Finset.range (s.grid.k+1), V l
  have hv' (l) : 0 ≤ V l := mul_nonneg (NNReal.coe_nonneg _) (ContinuousLinearMap.opNorm_nonneg _)
  have hr : 0 ≤ R := Finset.sum_nonneg fun _ _ => hv' _
  have hb (l) (hl : l ≤ s.grid.k) : V l ≤ R :=
    Finset.single_le_sum (f:=V) (fun _ _ => hv' _) (Finset.mem_range.mpr (Nat.lt_succ.mpr hl))
  have hz : d.JetCap X 0 := by
    intro l _
    rw [hv,zero_mul]
    simpa only [map_zero] using
      (Even.Bound.zero (μ:=ν₀) (p:=128) (H:=Op)).capped
  have hu := d.walk_128 X hz le_rfl hr hb hk l hl
  simp only [initialBill,hv,norm_zero,mul_zero,zero_mul,sub_zero] at hu
  obtain ⟨Y,hY,he⟩ := hu
  have he₀ := hY.upper
  rw [ENNReal.ofReal_zero,nonpos_iff_eq_zero] at he₀
  have hZ := (eLpNorm_eq_zero_iff hY.measured (by norm_num : (128:ℝ≥0∞) ≠ 0)).mp (by
    simpa only [Nat.cast_ofNat] using he₀)
  refine ⟨fun _ => 0,Even.Bound.zero,?_⟩
  filter_upwards [he,hZ] with z h₁ h₂
  exact h₁.trans_eq h₂

theorem charged_moment (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hm : 103 < m.H) :
    ∀ᶠ N in atTop, ∀ {A θ M : ℝ} {s : Gauge W φ m B A} {w : Input}
      (d : Board s w N θ M), A/2 ≤ -w.1 → ‖w.2.1.2.1‖ ≤ 1 →
      ∀ (X : TangentV) {Y : ℝ},
        ‖forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*Y →
        d.Higher X 256 Y (historyExponent m+52) := by
  have he := jet_capped_high W φ m B hm
  obtain ⟨T,hT⟩ := eventually_atTop.1 <| he.and
    ((annularGain_large 128).and (Room.coord_small (W:=W) (B:=B) φ m))
  let v := historyExponent m+52
  have hc' := historyExponent_nonneg m
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop (4*φ.radius)] with N ht hφ
  intro A θ M s w d hl hw X Y hf
  obtain ⟨hjet,hgain,hcoord⟩ := hT A (ht.trans d.fit.low)
  have heps : d.room.self_of_nhds.data.i.ε * φ.radius < 1 / 2 := by
    let r := d.room.self_of_nhds
    have hu : r.data.i.ε = Real.exp (-(-w.1)) := record_scale r.pos w.2.1
    rw [hu,Real.exp_neg,inv_mul_lt_iff₀ (Real.exp_pos _)]
    linarith only [d.fit.low,hφ,hl,Real.add_one_le_exp (-w.1)]
  have hy : 0 ≤ Y := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hf) (Real.exp_pos _)
  have hm {b : ℝ} (hb : b ≤ v) : Real.exp (b*A)*Y ≤ Real.exp (v*A)*Y :=
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hb s.pos.le)) hy
  refine ⟨hf.trans (hm (by unfold v;linarith only [hc'])),?_,?_⟩
  · intro l hℓ
    refine (hjet d hl hw X l hℓ).mono ((mul_le_mul_of_nonneg_left hf (Real.exp_pos _).le).trans ?_)
    rw [←mul_assoc,←Real.exp_add,show (historyExponent m+10)*A+13*A=(historyExponent m+23)*A by ring]
    exact hm (by unfold v;linarith only [hc'])
  · intro k hk l hℓ
    by_cases hz : forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X = 0
    · exact (d.idle_charge hz hk l hℓ).mono (by positivity)
    have hs := (balancing_norm s.pos.le hz).trans hf
    refine (d.response_ceiling (by decide : (128:ℕ) ≠ 0) hk X (hcoord _ heps _) hgain l hℓ).mono
      ((mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le).trans ?_)
    rw [←mul_assoc,←Real.exp_add,show (historyExponent m+39)*A + 13*A =
        (historyExponent m+52)*A by ring]

end Board
end Gauge
end Critical.Shield.Method.Vary
