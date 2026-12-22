import Critical.TransitArcGreenCharges
import Critical.TransitArcGreenVacant
import Critical.TransitArcGreenPointOffer
import Critical.TransitArcGreenPointJump
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcGreenSelectFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000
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

open Shot.Backheat Room

variable {i l n f o : ℕ} {η b ε D κ c : ℝ}
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "t₀" => s.grid.t (l+1)
local notation "window" => f+2+2*(4*n)
local notation "raise" => ((window)+2)*(6*n+7)
local notation "E₀" => Real.exp (c*A)*H

open Even
variable {E : Set (ℕ → Ω)} {a v : ℕ} {u γ : ℝ}
local notation "μ₀" => Measure.restrict (ν₀) (Room.frozenSafe (h₀) (level s N θ k))
local notation "entryOrder" => Board.order (window) (raise)

local instance arcGreenSelectSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance arcGreenSelectBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}

variable {lo D : ℕ}
local notation "R₀" => sensorRadius s l
local notation "loss" => Real.exp (-H*A)

local notation "D₀" => Directions (endLevel+1)
local notation "π₀" => coord (endLevel+1)
local notation "ℓ₀" => M*Real.log N
local notation "T₀" => (2*(|M*Real.log N|+1))^4



open Shot
local notation "ind" => level s N θ


variable {e r : ℕ}


local notation "ε₀" => Real.exp (-16*A)
local notation "u₀" => (historyExponent m+61)
local notation "hop" => (4*(r+2)+3)


def PointSlice (hk : k ≤ endIndex) (hi : i ≤ k) (X : TangentV) (p : PT)
    (ρ a₁ a₂ δ : ℝ) (E : Set (ℕ → Ω)) :=
  ∃ Y : (ℕ → Ω) → ℝ, Allowance W ρ 128 Y a₁ a₂ 0 δ ∧
    ∀ᵐ z ∂ν₀, z ∈ (h₀).safe (ind k) → z ∉ E → d.DeepVacant hk hi z p.2 →
      ‖Reading.report (d.site hk).positive (d.current hk (hi.trans hk) X z) p‖ ≤
        scaling w A (r₀) X * ‖Y z‖

theorem point_slice {hk : k ≤ endIndex} {hi : i ≤ k} {p : PT}
    (g : Regime C N θ) (hne : dist p.1 p.2 ≤ A^2*rad k)
    (h : d.PointOffer hk hi X p.2 ρ a₁ a₂ ε)
    (h' : Clearing.PointWatched d hk hi X p.2 E ρ a₁ a₂ ε) :
    d.PointSlice hk hi X p ρ (2*a₁) (2*a₂) (2*ε) E := by
  obtain ⟨Y,hY,hy⟩ := h
  obtain ⟨Z,hZ,hz⟩ := h'
  refine ⟨_,hY.joinTwo hZ,?_⟩
  filter_upwards [hy,hz] with z h₁ h₂ hs he hv
  have hs' := restart_safer (h₀) (d.level_le hk hi g) hs
  rw [d.old_report]
  refine (norm_sub_le _ _).trans ((add_le_add (h₁ hs' hv.small p hne rfl)
    (h₂ hs he hv p rfl)).trans ?_)
  rw [←mul_add,Real.norm_of_nonneg (by positivity : 0 ≤ ‖Y z‖+‖Z z‖)]

def pointLag (θ : ℝ) (n r : ℕ) := (pdepth θ 32+2)+2*Room.expandedCount n*r

def pointChoices (θ : ℝ) (n r k : ℕ) :=
  Finset.Icc (k-pointLag θ n r) (k-(pdepth θ 32+2))

theorem point_choices (g : Regime C N θ) (hk : k ≤ endIndex) (hj : j ≤ endIndex)
    (hkj : k ≤ j) (hs : d.DecisionSignals)
    (hn : 4 ≤ N) (hr : 2 ≤ θ*r)
    (hsmall : (A^2+1)*Real.sqrt (s.grid.t (ind k+1)) ≤ 1)
    (hlag : pointLag θ n r ≤ k) (hf : 4*pointLag θ n r+1 ≤ f)
    (hE : ∀ z ∉ E, Cloud.CompactPast s.grid (fun r => (h₀).frozenMask r z) (ind j) n f A)
    (p : PT) :
    ∀ z ∉ E, ∃ i ∈ pointChoices θ n r k, ∃ hi : i ≤ k, d.DeepVacant hk hi z p.2 := by
  intro z hz
  have hc : Cloud.CompactPast s.grid (fun r => (h₀).mask r z) (ind j) n f A := by
    intro a ha ha' y
    obtain ⟨U,hU,hh⟩ := hE z hz a ha ha' y
    refine ⟨U,hU,?_⟩
    intro v hv ht b hb hm
    change (h₀).mask v z b ≠ 0 at hm
    rw [hs.mask (hv.trans ha') z] at hm
    exact hh v hv ht b hb hm
  obtain ⟨i,hi,hu,hl,hv⟩ := d.slot_expanded g hk (d.level_le hj hkj g) hn hsmall hr
    (pdepth θ 32+2) hlag hf p.2 hc
  change k ≤ i + pointLag θ n r at hu
  exact ⟨i,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,hi,hv⟩

def EarlyMajor (hj : j ≤ endIndex) (hk : k ≤ endIndex) (X : TangentV) (lo : ℕ)
    (p : PT) (ρ a₁ a₂ : ℝ) (E : Set (ℕ → Ω)) : Prop :=
  ∃ (F : Pieces.Tape → ℝ) (Q : (ℕ → Ω) → ℝ),
    RawMajor W ρ 128 F a₁ a₂ (ε₀) ∧ Bound ν₀ 128 Q (Real.exp (-17*A)) ∧
    ∀ᵐ z ∂d.pointLaw k, z ∉ E → ∃ i, lo ≤ i ∧ ∃ hi : i ≤ k,
      ‖Reading.report (d.site hj).positive (d.current hj (hi.trans hk) X z) p‖ ≤
        scaling w A (r₀) X*(‖F (Pieces.project W z)‖+‖Q z‖)

theorem point_select {S : Finset ℕ} (g : Regime C N θ)
    (hk : k ≤ endIndex) (hj : j ≤ endIndex) (hkj : k ≤ j) (p : PT)
    (hS : ∀ i ∈ S, lo ≤ i ∧ i ≤ k)
    (hp : ∀ z ∉ E, ∃ i ∈ S, ∃ hi : i ≤ k, d.DeepVacant hk hi z p.2)
    (hh : ∀ i, ∀ h : i ∈ S, d.PointSlice hk (hS i h).2 X p ρ a₁ a₂ ε E)
    {b₁ b₂ : ℝ} (h₁ : S.card*a₁ ≤ b₁) (h₂ : S.card*a₂ ≤ b₂)
    (h₃ : S.card*ε ≤ Real.exp (-17*A)) :
    d.EarlyMajor hk hj X lo p ρ b₁ b₂ E := by
  classical
  unfold PointSlice at hh
  choose! Y hY hz using hh
  have hh := Allowance.finite_window S Y hY
  rw [mul_zero] at hh
  obtain ⟨F,Q,hF,hQ,hm⟩ := hh.mono h₁ h₂ (Real.exp_pos _).le h₃
  refine ⟨F,Q,hF,hQ,?_⟩
  have hsafe : ∀ᵐ z ∂d.pointLaw j, z ∈ (h₀).safe (ind k) :=
    (ae_restrict_mem ((h₀).safe_meas (d.restart_level_open hj).le)).mono
      (fun _ hz => restart_safer (h₀) (d.level_le hj hkj g) hz)
  have he := (ae_ball_iff S.countable_toSet).mpr hz
  filter_upwards [hsafe,ae_restrict_of_ae he,ae_restrict_of_ae hm] with z hs hz hm
  intro h
  obtain ⟨i,hi,hik,hv⟩ := hp z h
  refine ⟨i,(hS i hi).1,hik.trans hkj,(hz i hi hs h hv).trans ?_⟩
  have hl := Finset.single_le_sum (f:=fun r => ‖Y r z‖) (fun _ _ => norm_nonneg _) hi
  exact mul_le_mul_of_nonneg_left (hl.trans ((Real.le_norm_self _).trans hm))
    (Shot.factor_pos A (r₀) w.2.1.2.1 X).le

end Board
end Gauge
end Critical.Shield.Method.Vary
