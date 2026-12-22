import PaperAlignment.FormSourceFrames
import PaperAlignment.FormSourceZoom

/-! All operator and peak limits along a single subsequence on the
original noise event. The field in the weighted error is precisely
the same as the one in the potential limit. -/
noncomputable section
namespace Critical.Shield.Alarm.Selection
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Method Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance rawInputReadoutFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 3500

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J L T : ℝ} {q : Plan β} {m : Method q.setup}
  {rates : Contact.Rates} {e : TailRange} {a : Course (Space Ω) m}
  {k j : ℕ}
open Method.Vary OffBall.Source Mass.Force Scan Contact.HeatBudget MeanPath


open OffBall
variable {H p : ℝ}

variable [ζ₀ : PrefixWidth]



variable {v : ℕ → Visit (supply P) (CourseRange W φ m L B)} {X : ℕ → Set (Space Ω)}
  {f : ℕ → Frame Ω m} {E : ℕ → Set (ℕ → Ω)} {zero : Bool}

structure SourceLimits (b : ThermalChoice W φ v H p X) (a : b.Spatial) (z : ℕ → ℕ → Ω) : Prop where
  same : ∀ n, SameObservation (b.records n) (restore W (z n)) (b.selected.ω n)
  incoming : ∀ d f g, Tendsto (fun n =>
    ⟪f,incomingInverse (b.records (a.ξ n)) (restore W (z (a.ξ n))) d g⟫_ℝ) atTop
      (𝓝 ⟪f,b.selected.operators.x.R d g⟫_ℝ)
  outgoing : ∀ d f g, Tendsto (fun n =>
    ⟪f,outgoingInverse (b.records (a.ξ n)) (restore W (z (a.ξ n))) d g⟫_ℝ) atTop
      (𝓝 ⟪f,b.selected.operators.both.Rpost d g⟫_ℝ)
  potential : ∀ d f g, Tendsto (fun n =>
    ⟪(b.records (a.ξ n)).observedAt d ζ₀.pos (restore W (z (a.ξ n))) f,g⟫_ℝ) atTop
      (𝓝 ⟪b.selected.operators.T d f,g⟫_ℝ)
  marked : ∀ d f g, Tendsto (fun n =>
    ⟪applied (b.records (a.ξ n)) d ζ₀.pos f (restore W (z (a.ξ n))),
      applied (b.records (a.ξ n)) d ζ₀.pos g (restore W (z (a.ξ n)))⟫_ℝ) atTop
      (𝓝 ⟪f,a.D d g⟫_ℝ)
  scalar : ∀ f g, Tendsto (fun d => ⟪f,a.D d g⟫_ℝ) atTop
    (𝓝 (Mark.scalarJ b.x b.M*⟪f,g⟫_ℝ))
  error : Weighted.PaperError b.selected.operators.T b.profile
    (fun j => ζ₀.σ * b.selected.operators.x.depth j)
    (fun j => Real.sqrt (b.selected.operators.x.depth j))
  peaks : ∀ d m i, Tendsto (fun n =>
    Rows.row (b.records (a.ξ n)) ζ₀.pos (restore W (z (a.ξ n))) d m i) atTop
      (𝓝 (a.cells d m i))
  squares : ∀ d m : ℕ, Tendsto (fun n =>
    Rows.energy (b.records (a.ξ n)) ζ₀.pos d (m+1) (restore W (z (a.ξ n)))) atTop
      (𝓝 (∑ i, a.cells d m i ^ 2))
  bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ d m, ∑ i, a.cells d m i ^ 2 ≤ Rows.growth K d m

theorem source_limits (b : ThermalChoice W φ v H p X) (a : b.Spatial) (z : ℕ → ℕ → Ω)
    (h : ∀ n, SameObservation (b.records n) (restore W (z n)) (b.selected.ω n)) :
    SourceLimits b a z := by
  let x := b.selected.operators.x
  have ht := a.mono.tendsto_atTop
  refine ⟨h,?_,?_,?_,?_,a.scalar,b.paper_error,?_,?_,a.bound⟩
  · intro d f g
    refine (((x.limits d).weak f g).comp ht).congr' (.of_forall fun n => ?_)
    exact congrArg (fun U : RealOp => ⟪f,U g⟫_ℝ)
      (((h (a.ξ n)).incoming d).trans (incoming_eq (x.track (a.ξ n)) d)).symm
  · intro d f g
    refine (((b.selected.operators.both.post d).weak f g).comp ht).congr' (.of_forall fun n => ?_)
    have hr : (b.records (a.ξ n)).p.Origin W φ (L+1) B := (b.records (a.ξ n)).allowed
    exact congrArg (fun U : RealOp => ⟪f,U g⟫_ℝ)
      (((h (a.ξ n)).outgoing d).trans (outgoing_eq (x.track (a.ξ n)) hr.regular d)).symm
  · intro d f g
    refine (a.potential d f g).congr' (.of_forall fun n => ?_)
    exact congrArg (fun U : RealOp => ⟪U f,g⟫_ℝ) ((h (a.ξ n)).observed d ζ₀.pos).symm
  · intro d f g
    refine (a.marked d f g).congr' (.of_forall fun n => ?_)
    simp only [(h (a.ξ n)).applied_eq,response_applied]
    <;> rfl
  · intro d m i
    exact (a.peaks d m i).congr' (.of_forall fun n => ((h (a.ξ n)).rows _ _ _ _).symm)
  · intro d m
    exact (a.squares d m).congr' (.of_forall fun n => ((h (a.ξ n)).squares _ _ _).symm)

theorem SourceRealization.outputs (h : SourceRealization W φ L B H f p E zero) :
    ∃ (ρ : ℕ → ℕ) (v : ℕ → Visit (supply P) (CourseRange W φ m L B)),
      StrictMono ρ ∧ (∀ n, (v n).p = (f (ρ n)).a ∧ (v n).j = (f (ρ n)).j ∧
        (v n).site.z = (f (ρ n)).center) ∧
      ∃ (X : ℕ → Set (Space Ω)) (b : ThermalChoice W φ v H p X) (a : b.Spatial)
        (z : ℕ → ℕ → Ω), (zero = true → b.profile = 0) ∧
        StrictMono (ρ ∘ b.σ ∘ b.selected.ρ ∘ a.ξ) ∧
        (∀ n, z (a.ξ n) ∈ E (ρ (b.σ (b.selected.ρ (a.ξ n))))) ∧ SourceLimits b a z := by
  obtain ⟨ρ,v,hρ,hv,X,b,hb,⟨a⟩,z,hz⟩ := h
  refine ⟨ρ,v,hρ,hv,X,b,a,z,hb,hρ.comp (b.mono.comp (b.selected.mono.comp a.mono)),
    fun n => (hz (a.ξ n)).1,source_limits b a z ?_⟩
  exact fun n => same_observation (v := b.records n) (W := W) (φ := φ)
    (L := L+1) (B := B) (b.records n).allowed ((hz n).2 _ le_rfl)

end Critical.Shield.Alarm.Selection

#print axioms Critical.Shield.Alarm.Selection.SourceRealization.outputs
