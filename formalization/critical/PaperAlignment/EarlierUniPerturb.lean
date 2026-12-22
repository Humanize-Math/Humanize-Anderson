import PaperAlignment.EarlierLinearInsertion
import PaperAlignment.EarlierBriefWarmSingle

/-! All physically admissible perturbations lie in a single real vector space. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierUniPerturbUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local notation "EP" => Op × Input × (ℕ → Op)
local notation "CRow" => C(UnitTorus,ℝ)
local notation "obs" => s.grid.firstFace y
local notation "n₀" => (⌊A⌋₊:ℝ)
variable {v : ℕ → Ω} {X : TangentV} {O : EP}
variable {σ : ℝ} {a : EarlierDrift} {x : UnitTorus} {p : PT}
open SignedKernel

def uniRate (v : ℕ → Ω) (O : EP) (j : ℕ) :=
  (h₀).maskRate j v O.2.1 (O.2.2 j)

def uniPrefix (i : ℕ) (v : ℕ → Ω) (O : EP) (j : ℕ) :=
  ∑ l ∈ Finset.Ico (ind i) j, s.update l (d.uniRate v O l)

theorem uniPrefix_add (i : ℕ) (v : ℕ → Ω) (O U : EP) (hj : j ≤ s.grid.k) :
    d.uniPrefix i v (O+U) j = d.uniPrefix i v O j + d.uniPrefix i v U j := by
  unfold uniPrefix
  rw [←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l hl => ?_
  have h := (Finset.mem_Ico.mp hl).2.trans_le hj
  simp only [uniRate,Prod.snd_add,Prod.fst_add,Pi.add_apply,(h₀).earlier_mask_pair_add h,map_add]

theorem uniPrefix_scale (i : ℕ) (v : ℕ → Ω) (c : ℝ) (O : EP) (hj : j ≤ s.grid.k) :
    d.uniPrefix i v (c • O) j = c • d.uniPrefix i v O j := by
  unfold uniPrefix
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  have h := (Finset.mem_Ico.mp hl).2.trans_le hj
  simp only [uniRate,Prod.smul_snd,Prod.smul_fst,Pi.smul_apply,(h₀).earlier_mask_pair_scale h,map_smul]

def uniPrefixMap (i : ℕ) (v : ℕ → Ω) (hj : j ≤ s.grid.k) : EP →ₗ[ℝ] Op where
  toFun O := d.uniPrefix i v O j
  map_add' O U := d.uniPrefix_add i v O U hj
  map_smul' c O := d.uniPrefix_scale i v c O hj

def UniRule (y : ℝ) (hi : i ≤ endIndex) (v : ℕ → Ω) (O : EP) :=
  ∀ j ∈ Finset.Ico (ind i) (s.grid.firstFace y),
  ∀ (hj : j < s.grid.k) (f : UnitTorusL2),
    let a := s.scheduled d.fit d.small hi
    let g := (h₀).selected hj v f
    (h₀).earlierRow hj v O.2.1 (O.2.2 j) f =
      -((h₀).earlierFocusedOld hj a.bound a.arc v f O.1).re -
      (⟪g,d.uniPrefix i v O j g⟫_ℂ).re/s.grid.t (j+1)

theorem uni_rule_add {hi : i ≤ endIndex} (h : d.UniRule y hi v O) {U : EP} (g : d.UniRule y hi v U) :
    d.UniRule y hi v (O+U) := by
  intro j hj hj' f
  simp only [Prod.snd_add,Prod.fst_add,Pi.add_apply,(h₀).earlier_pair_add hj',h j hj hj',g j hj hj',
    d.uniPrefix_add i v O U hj'.le,earlierFocusedOld,ContinuousLinearMap.add_apply,
    inner_add_right,mul_add,Complex.add_re]
  ring

theorem uni_rule_scale {hi : i ≤ endIndex} (c : ℝ) (h : d.UniRule y hi v O) :
    d.UniRule y hi v (c • O) := by
  intro j hj hj' f
  simp only [Prod.smul_snd,Prod.smul_fst,Pi.smul_apply,(h₀).earlier_focused_scale hj',h j hj hj']
  simp only [d.uniPrefix_scale i v c O hj'.le,earlierFocusedOld,ContinuousLinearMap.smul_apply,
    ←Complex.coe_smul,inner_smul_right,←mul_assoc,←Complex.ofReal_mul,Complex.re_ofReal_mul]
  ring

def uniDomain (y : ℝ) (hi : i ≤ endIndex) (v : ℕ → Ω) : Submodule ℝ (EP) where
  carrier := {O | d.UniRule y hi v O}
  add_mem' := fun h g => d.uni_rule_add (hi:=hi) h g
  smul_mem' := fun c _ h => d.uni_rule_scale (hi:=hi) c h
  zero_mem' := by
    change d.UniRule y hi v 0
    intro j hj hj' f
    have hz : d.uniPrefix i v 0 j = 0 := map_zero (d.uniPrefixMap i v hj'.le)
    have h0 := (h₀).earlier_focused_scale hj' v 0 0 0 f
    simp only [zero_smul,zero_mul] at h0
    simp only [Prod.fst_zero,Prod.snd_zero,Pi.zero_apply,h0,hz,earlierFocusedOld,
      ContinuousLinearMap.zero_apply,inner_zero_right,mul_zero,Complex.zero_re,zero_div,neg_zero,sub_zero]

def uniPhysical (hi : i ≤ endIndex) (X : TangentV) (v : ℕ → Ω) : EP :=
  let c := scaling w A (r₀) X
  (d.current hi hi X v,c • passing w A (r₀) X,c • d.state hi X v)

theorem uni_physical_prefix (hi : i ≤ endIndex) (X : TangentV) (v : ℕ → Ω) (hj : j ≤ s.grid.k) :
    d.uniPrefix i v (d.uniPhysical hi X v) j = scaling w A (r₀) X • d.earlierFrozenPrefix hi X v j := by
  unfold uniPrefix earlierFrozenPrefix
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  have h := (Finset.mem_Ico.mp hl).2.trans_le hj
  simp only [uniRate,uniPhysical,Pi.smul_apply,(h₀).earlier_mask_pair_scale h,map_smul,inserted]

theorem uni_physical {hi : i ≤ endIndex} (h : d.EarlierProbeState (y:=y) i hi X v) :
    d.uniPhysical hi X v ∈ d.uniDomain y hi v := by
  change d.UniRule y hi v (d.uniPhysical hi X v)
  intro j hj hj' f
  dsimp only
  rw [d.uni_physical_prefix hi X v hj'.le]
  simp only [uniPhysical,Pi.smul_apply,(h₀).earlier_focused_scale hj',h j hj hj']
  simp only [ContinuousLinearMap.smul_apply,←Complex.coe_smul,inner_smul_right,Complex.re_ofReal_mul]
  have hc : 0 < scaling w A (r₀) X := Shot.factor_pos A (r₀) w.2.1.2.1 X
  have ht := s.grid.pos (j+1)
  field_simp
  <;> ring


end Board
end Gauge
end Critical.Shield.Method.Vary
end