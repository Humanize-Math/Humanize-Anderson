import PaperAlignment.EarlierBriefScoreKernel
import Critical.MeterSensorPhysical

/-! Choose velocity-independent kernels and replay the exact physical updates in time order. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierBriefSeriesUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {σ J₀ C₀ δ₀ ξ F G : ℝ} {a : EarlierDrift}
variable {hσ : 0 < σ} {v : ℕ → Ω} {x : UnitTorus}
local notation "n₀" => (⌊A⌋₊:ℝ)
local notation "rʲ" => Real.sqrt (s.grid.t (j+1))

def BriefLegCert (d : Board s w N θ M) (hi : i ≤ endIndex) (hσ : 0 < σ)
    (a : EarlierDrift) (n : ℕ) (v : ℕ → Ω) (hj : j < s.grid.k) (u : UnitTorus)
    (l : Fin (m.probes (Real.sqrt (s.grid.t (j+1)))).m) (V : PT → ℂ) :=
  let τ := s.scheduled d.fit d.small hi
  let b := d.site hi
  let t := s.grid.t (j+1)
  let r := Real.sqrt t
  let D := (stripPulse a.hκ*a.L)^2 * A^(n*7+6)
  let E := pulseLoss t b.S (a.L*A^2) A a.γ
  let f := (m.probes r).p l u
  StripKernel (u,u) r a.κ (D/r^8) V ∧
     ∀ T : Op,
     ‖d.room.self_of_nhds.earlierFocusedOld hj τ.bound τ.arc v f T -
       ∫ z, V z * Reading.shortReport b.positive hσ T z ∂ν₂‖ ≤ E*(b.S*‖T‖)

/-- The signed kernel table has neither a velocity nor a trial operator argument. -/
def briefLeg (d : Board s w N θ M) (hi : i ≤ endIndex) (hσ : 0 < σ)
    (a : EarlierDrift) (n : ℕ) (v : ℕ → Ω) (hj : j < s.grid.k) (u : UnitTorus)
    (l : Fin (m.probes (Real.sqrt (s.grid.t (j+1)))).m) : PT → ℂ := by
  classical
  exact if h : ∃ V, d.BriefLegCert hi hσ a n v hj u l V then h.choose else 0

variable {d} {e}

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem brief_leg_chosen {hi : i ≤ endIndex} {hj : j < s.grid.k} {u : UnitTorus}
    (hu : d.BriefScoreKernel hi hσ a n v hj u) (l : Fin (m.probes (Real.sqrt (s.grid.t (j+1)))).m) :
    d.BriefLegCert hi hσ a n v hj u l (d.briefLeg hi hσ a n v hj u l) := by
  classical
  have hh : ∃ V, d.BriefLegCert hi hσ a n v hj u l V := hu l
  unfold briefLeg
  rw [dif_pos hh]
  exact hh.choose_spec

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem brief_leg_everywhere {hi : i ≤ endIndex} {hj : j < s.grid.k} (u : UnitTorus)
    (l : Fin (m.probes (Real.sqrt (s.grid.t (j+1)))).m) :
    let r := Real.sqrt (s.grid.t (j+1))
    let D := (stripPulse a.hκ*a.L)^2 * A^(n*7+6)
    StripKernel (u,u) r a.κ (D/r^8) (d.briefLeg hi hσ a n v hj u l) := by
  classical
  intro r D
  unfold briefLeg
  split_ifs with h
  · exact h.choose_spec.1
  have := s.pos
  exact ⟨integrable_const (μ:=ν₂) (0:ℂ),fun _ => by rw [Pi.zero_apply,norm_zero]; unfold stripEnvelope D; positivity⟩

variable (d)

def briefRebuild (j : ℕ) (v : ℕ → Ω)
    (Q : UnitTorus → Fin (m.probes (Real.sqrt (s.grid.t (j+1)))).m → ℝ) :=
  let hr := Real.sqrt_pos.mpr (s.grid.pos (j+1))
  let η := m.input W s.grid ⌊A⌋₊ j (restore W v)
  let h := d.room.self_of_nhds
  let G := fun u => fderiv ℝ (first m.H) (score (h.frozenVector j v u))
    (fderiv ℝ score (h.frozenVector j v u) (Q u))
  activateRate η (m.d.spread hr (h.frozenOutput j v)) (m.d.spread hr G)

def briefScore (hi : i ≤ endIndex) (hσ : 0 < σ) (a : EarlierDrift) (n : ℕ) (v : ℕ → Ω)
    (hj : j < s.grid.k) (c : ℝ) (F : PT → ℂ) (D : Op) (u : UnitTorus)
    (l : Fin (m.probes (Real.sqrt (s.grid.t (j+1)))).m) :=
  let t := s.grid.t (j+1)
  let f := (m.probes (Real.sqrt t)).p l u
  let g := d.room.self_of_nhds.selected hj v f
  let K := d.briefLeg hi hσ a n v hj u l
  show ℝ from -(∫ z, K z * F z ∂ν₂).re - c * ((⟪g,D g⟫_ℂ).re/t)

def briefResidual (hi : i ≤ endIndex) (hσ : 0 < σ) (a : EarlierDrift) (n : ℕ) (v : ℕ → Ω)
    (hj : j < s.grid.k) (X : TangentV) (u : UnitTorus)
    (l : Fin (m.probes (Real.sqrt (s.grid.t (j+1)))).m) :=
  let c := scaling w A (r₀) X
  let Q := d.room.self_of_nhds.frozenVectorRate j v (passing w A (r₀) X) (d.state hi X v j)
  let F := fun z => d.briefWarmEntry hσ hi X z v
  c*Q u l - d.briefScore hi hσ a n v hj c F (d.earlierFrozenPrefix hi X v j) u l

def briefReplay (hi : i ≤ endIndex) (hσ : 0 < σ) (a : EarlierDrift) (n : ℕ) (v : ℕ → Ω)
    (hj : j < s.grid.k) (c : ℝ) (F : PT → ℂ) (D : Op)
    (E : UnitTorus → Fin (m.probes (Real.sqrt (s.grid.t (j+1)))).m → ℝ) :=
  d.briefRebuild j v fun u l => (d.briefScore hi hσ a n v hj c F D u l + E u l)/c

theorem brief_replay_exact (hi : i ≤ endIndex) (hσ : 0 < σ) (a : EarlierDrift) (n : ℕ)
    (v : ℕ → Ω) (hj : j < s.grid.k) (X : TangentV) :
    let c := scaling w A (r₀) X
    let F := fun z => d.briefWarmEntry hσ hi X z v
    d.briefReplay hi hσ a n v hj c F (d.earlierFrozenPrefix hi X v j) (d.briefResidual hi hσ a n v hj X)
      = d.inserted hi X v j := by
  intro c F
  have hc : 0 < c := Shot.factor_pos A (r₀) w.2.1.2.1 X
  have he : (fun u l => (d.briefScore hi hσ a n v hj c F (d.earlierFrozenPrefix hi X v j) u l +
      d.briefResidual hi hσ a n v hj X u l)/c) =
      d.room.self_of_nhds.frozenVectorRate j v (passing w A (r₀) X) (d.state hi X v j) := by
    funext u l
    unfold briefResidual
    change (_ + (c * _ - d.briefScore hi hσ a n v hj c F (d.earlierFrozenPrefix hi X v j) u l))/c = _
    rw [←add_sub_assoc,add_sub_cancel_left,mul_div_cancel_left₀ _ hc.ne']
  unfold briefReplay inserted
  rw [he,d.room.self_of_nhds.rate_sensor hj]
  rfl

/-- The recursion uses no velocity apart from its scalar normalization,
the observed boundary array and the separately estimated errors. -/
def briefSeries (hi : i ≤ endIndex) (hσ : 0 < σ) (a : EarlierDrift) (n : ℕ) (v : ℕ → Ω)
    (c : ℝ) (F : PT → ℂ)
    (E : ∀ j, j < s.grid.k → UnitTorus → Fin (m.probes (Real.sqrt (s.grid.t (j+1)))).m → ℝ) :
    ℕ → Op
  | 0 => 0
  | j+1 =>
      let D := briefSeries hi hσ a n v c F E j
      if hj : j < s.grid.k then
        if ind i ≤ j then D + s.update j (d.briefReplay hi hσ a n v hj c F D (E j hj)) else D
      else D

theorem brief_series_exact (hi : i ≤ endIndex) (hσ : 0 < σ) (a : EarlierDrift) (n : ℕ)
    (v : ℕ → Ω) (X : TangentV) {l : ℕ} (hl : l ≤ s.grid.k) :
    let c := scaling w A (r₀) X
    let F := fun z => d.briefWarmEntry hσ hi X z v
    let E := fun j (hj : j < s.grid.k) => d.briefResidual hi hσ a n v hj X
    d.briefSeries hi hσ a n v c F E l = d.earlierFrozenPrefix hi X v l := by
  intro c F E
  induction l with
  | zero => simp [briefSeries,earlierFrozenPrefix]
  | succ j ih =>
    rw [briefSeries]
    rw [dif_pos (show j < s.grid.k from hl),ih (Nat.le_of_succ_le hl)]
    by_cases hj : ind i ≤ j
    · rw [if_pos hj]
      change _ + s.update j (d.briefReplay hi hσ a n v (show j < s.grid.k from hl)
        (scaling w A (r₀) X) (fun z => d.briefWarmEntry hσ hi X z v)
        (d.earlierFrozenPrefix hi X v j) (d.briefResidual hi hσ a n v (show j < s.grid.k from hl) X)) = _
      rw [d.brief_replay_exact]
      unfold earlierFrozenPrefix
      rw [Finset.sum_Ico_succ_top hj]
    rw [if_neg hj]
    have hu := not_le.mp hj
    simp only [earlierFrozenPrefix,Finset.Ico_eq_empty_of_le hu.le,
      Finset.Ico_eq_empty_of_le (Nat.succ_le_of_lt hu),Finset.sum_empty]

#print axioms brief_series_exact


end Board
end Gauge
end Critical.Shield.Method.Vary
end