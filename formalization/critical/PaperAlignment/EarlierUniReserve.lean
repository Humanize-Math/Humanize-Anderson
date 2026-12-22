import PaperAlignment.EarlierUniPerturb
import PaperAlignment.EarlierSplitSup

/-! The old RMS cost and every intermediate frozen tail form one seminorm, with no loss in the number of grid levels. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierUniReserveUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local notation "δ₀" => 10*q.setup.δ

def uniKinetic : EP →ₗ[ℝ] MatrixData where
  toFun O := kinetic O.2.1.2.1
  map_add' x y := by simp only [Prod.snd_add,Prod.fst_add,map_add]
  map_smul' c x := by simp only [Prod.smul_snd,Prod.smul_fst,RingHom.id_apply,map_smul]

def uniState (j : ℕ) : EP →ₗ[ℝ] Op where
  toFun O := O.2.2 j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem uni_fee_cost (s : Gauge W φ m B A) (j : ℕ) :
    Cost (fun O : EP => earlierFormFee s j O.2.1 (O.2.2 j)) := by
  have ht := s.grid.pos (j+1)
  have hd : 0 < (δ₀) := mul_pos (by norm_num) q.setup.pos
  have hm := div_nonneg q.setup.bound s.startTime_pos.le
  have hv := Cost.of_norm uniKinetic
  have hD := Cost.of_norm (uniState j)
  have hr := div_nonneg ht.le hd.le
  have hp := ((hv.factor (by norm_num : (0:ℝ) ≤ 8)).right (add_nonneg zero_le_one (mul_nonneg hm hr))).sum
    ((((hv.factor (by norm_num : (0:ℝ) ≤ 128)).divide ht.le).sum hD).right hr)
  exact (hp.right hd.le).divide ht.le

def uniTail (i : ℕ) (v : ℕ → Ω) (δ ξ : ℝ) (j : ℕ) (O : EP) :=
  earlierFormFee s j O.2.1 (O.2.2 j)*Real.exp (-ξ*A)/s.startTime +
    ‖d.uniPrefix i v O j‖*Real.exp (-(δ*(A^2/10)))

theorem uni_tail_cost (i : ℕ) (v : ℕ → Ω) (δ ξ : ℝ) (hj : j ≤ s.grid.k) :
    Cost (d.uniTail i v δ ξ j) :=
  (((uni_fee_cost s j).right (Real.exp_pos (-ξ*A)).le).divide s.startTime_pos.le).sum
    ((Cost.of_norm (d.uniPrefixMap i v hj)).right (Real.exp_pos (-(δ*(A^2/10)))).le)

def uniLoss (hi : i ≤ endIndex) (y : ℝ) (a : EarlierDrift) (O : EP) :=
  let b := d.site hi
  Real.exp A * (pulseLoss ((Real.exp y)^2) b.S (a.L*A^2) A a.γ*(b.S*‖O.1‖))

theorem uni_loss_cost (hi : i ≤ endIndex) (y : ℝ) (a : EarlierDrift) :
    Cost (d.uniLoss hi y a) := by
  have hb := (d.site hi).positive
  have hv : 0 ≤ pulseLoss ((Real.exp y)^2) (d.site hi).S (a.L*A^2) A a.γ := by
    unfold pulseLoss;positivity
  exact (((Cost.of_norm (LinearMap.fst ℝ Op (Input × (ℕ → Op)))).factor hb.le).factor hv).factor
    (Real.exp_pos _).le

def UniProvision (hi : i ≤ endIndex) (y : ℝ) (a : EarlierDrift) (δ ξ : ℝ)
    (v : ℕ → Ω) (Y : EP → ℝ) :=
  Cost Y ∧ ∀ O t, Y O ≤ t ↔ d.uniLoss hi y a O ≤ t ∧
    ∀ j ∈ Finset.Ico (ind i) (s.grid.firstFace y), d.uniTail i v δ ξ j O ≤ t

include e in
theorem uni_provision (hi : i ≤ endIndex) (a : EarlierDrift) (δ ξ : ℝ) (v : ℕ → Ω) :
    ∃ Y, d.UniProvision hi y a δ ξ v Y := by
  apply (d.uni_loss_cost hi y a).finance
  intro j hj
  exact d.uni_tail_cost i v δ ξ ((Finset.mem_Ico.mp hj).2.trans_le e.bound).le

theorem uni_tail_physical (hi : i ≤ endIndex) (X : TangentV) (v : ℕ → Ω) (δ ξ : ℝ)
    (hj : j ≤ s.grid.k) :
    d.uniTail i v δ ξ j (d.uniPhysical hi X v) = scaling w A (r₀) X * d.focusTail hi X v δ ξ j := by
  let c := scaling w A (r₀) X
  have hc : 0 < c := Shot.factor_pos A (r₀) w.2.1.2.1 X
  have hf := (uni_fee_cost s j).scale c (0,passing w A (r₀) X,d.state hi X v)
  simp only [Prod.smul_snd,Prod.smul_fst,Pi.smul_apply,abs_of_pos hc] at hf
  unfold uniTail focusTail
  rw [d.uni_physical_prefix hi X v hj,_root_.norm_smul (scaling w A (r₀) X) (d.earlierFrozenPrefix hi X v j),Real.norm_eq_abs,abs_of_pos hc]
  simp only [uniPhysical,Pi.smul_apply,←show c = scaling w A (r₀) X from rfl,hf]
  ring

include e in
theorem uni_provision_physical {hi : i ≤ endIndex} {Y : EP → ℝ} {δ ξ J : ℝ}
    (h : d.UniProvision hi y a δ ξ v Y) (hp : d.BriefWarmReserve hi X y a δ ξ v J) :
    Y (d.uniPhysical hi X v) ≤ J := by
  refine (h.2 _ _).mpr ⟨hp.2.1,fun j hj => ?_⟩
  rw [d.uni_tail_physical hi X v δ ξ ((Finset.mem_Ico.mp hj).2.trans_le e.bound).le]
  have hc : 0 < scaling w A (r₀) X := Shot.factor_pos A (r₀) w.2.1.2.1 X
  exact (le_div_iff₀' hc).mp (hp.2.2 j hj)


end Board
end Gauge
end Critical.Shield.Method.Vary
end