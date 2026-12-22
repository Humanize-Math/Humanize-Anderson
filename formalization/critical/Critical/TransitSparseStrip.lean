import Critical.TransitSparseMeter
import Critical.TransitHeatFarRaw

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitSparseStripInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Shot
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input}
variable {x y : ℝ} (p : s.Shot y) (r : s.Shot x) (h : s.Room w)
local notation "a₀" => h.contact p.bound p.arc
local notation "b₀" => h.contact r.bound r.arc
local notation "i₀" => s.grid.firstFace x
local notation "j₀" => s.grid.firstFace y
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "ν" => (Measure.restrict ν₀ (h.safe j₀))


namespace Sparse
open Room
open Trajectory (direction)
variable {v : Input} {U : ℕ → (ℕ → Ω) → UnitTorusOperator}

def velocity (v : Input) (U : ℕ → (ℕ → Ω) → UnitTorusOperator)
    (l : ℕ) (z : ℕ → Ω) := h.jet v s.surface l z + U l z

theorem entry_meas {i : ℕ} (hi : i ≤ j₀) (hw : ∀ᶠ u in 𝓝 w, s.Room u)
    (hu : AEStronglyMeasurable (U i) ((ν₀).restrict (h.safe i))) :
    AEStronglyMeasurable (fun z => sandwich (a₀) z v.2.1 (velocity h v U i z)) ν := by
  have hb : StronglyMeasurable (a₀).b.V := by
    have hh := s.potential_meas (j₀) w
    rw [funext (h.potential (j₀))] at hh
    exact hh
  have hg := green_meas (a₀) hb
  have hc := insertion_meas (a₀) hb v.2.1
  have hs : h.safe (j₀) ⊆ h.safe i := by
    intro z hz h'
    apply hz
    rcases h' with h'|h'
    · exact Or.inl h'
    obtain ⟨l,hl,he⟩ := mem_iUnion₂.mp h'
    exact Or.inr (mem_iUnion₂.mpr ⟨l,Finset.range_mono hi hl,he⟩)
  have he := ((h.jet_meas hw (hi.trans p.bound) v).add hu).mono_measure
    (Measure.restrict_mono hs le_rfl)
  exact (hg.aestronglyMeasurable.mul
    (hc.aestronglyMeasurable.add (he.mul hg.aestronglyMeasurable))).const_smul
      ((-((a₀).base^2)⁻¹ : ℝ):ℂ)

variable [StandardBorelSpace Ω] [Nonempty Ω]

def Ready (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B A : ℝ) : Prop :=
  ∀ {s : Gauge W φ m B A} {w : Input} {y : ℝ}
    (p : s.Shot y) (h : s.Room w), -A ≤ y → y ≤ -β*A → A ≤ -w.1 →
    (∀ᶠ u in 𝓝 w, s.Room u) →
    (∀ l < s.grid.firstFace y, ∀ j, (ν₀).real (h.alarmCell l j) ≤
      Real.exp ((12/5)*s.grid.logPoint (l+1)+1)) →
    ∀ {i : ℕ} {D : ℝ}, i ≤ s.grid.firstFace y → 0 ≤ D → D ≤ Real.exp (-A/9) →
    ∀ {Γ I : Type} [MeasurableSpace Γ] (u : h.RawMotion (s.grid.firstFace y) Γ I),
    (∀ l ∈ Finset.Ico i (s.grid.firstFace y), u.off (l+1)) →
    ∀ (v : State) (U : ℕ → (ℕ → Ω) → UnitTorusOperator),
    (∀ j, u.response j =ᵐ[ν₀] U j) →
    Estimates p h (direction v) (velocity h (direction v) U) i D →
    p.StripMotions h v (Rate (direction v) A (Real.exp (-A/9)) y)

theorem ready (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) :
    ∀ᶠ A in atTop, Ready W φ m B A := by
  have ht : Tendsto (fun n : ℝ => Real.exp (-n)*φ.radius) atTop (𝓝 0) := by
    simpa only [zero_mul,Function.comp_def] using
      (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).mul_const φ.radius
  filter_upwards [RawMotion.transport W φ m B, RawMotion.window_response W φ m B,
    eventually_ge_atTop (transportStart β),absorb q.setup.loss.K q.beta,
    ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with A hT hL hA ha hε
  intro s w y p h hy hy' hw hu he i D hi hd hD Γ I _ d hoff v U hU hE
  have h₀ : h.data.i.ε * φ.radius < 1/2 := by
    rw [Room.data,record_scale]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (neg_le_neg hw)) φ.radius_nonneg) hε
  obtain ⟨h₂,h₃⟩ := hT h p h₀ d
  refine ⟨_,h₃.annular hA hy,h₂.thermal hA hy,?_⟩
  have h₄ := (hL h hu h₀ d).carry p.bound hoff (direction v)
  have h₅ := Propagates.along h h₄
  have h₆ := ae_all_iff.mpr hU
  have h₇ := ha hy' ((Nat.cast_le.mpr ((Nat.sub_le _ i).trans p.bound)).trans s.grid.count) hD
    (direction v)
  have hm := p.terminal_meas h hu (direction v) (d.strong p.bound)
  have hm' := entry_meas p h (v:=direction v) (U:=U) hi hu
    ((d.strong (hi.trans p.bound)).congr (ae_restrict_of_ae (hU i)))
  have heq : p.terminal h (direction v) (p.shiftedJet h (direction v) (d.response (s.grid.firstFace y)))
      =ᵐ[(ν₀).restrict (h.safe (s.grid.firstFace y))]
      fun z => sandwich (h.contact p.bound p.arc) z (direction v).2.1
        (velocity h (direction v) U (s.grid.firstFace y) z) := by
    filter_upwards [ae_restrict_of_ae (hU (s.grid.firstFace y))] with z hz
    simp only [terminal,shiftedJet,velocity,hz]
  have hc := local_estimate p h hi hd h₇ he hE (hm.congr heq) hm'
  have hf : ∀ᵐ z ∂((ν₀).restrict (h.safe (s.grid.firstFace y))),
      h.Follows z (direction v) (fun k => velocity h (direction v) U k z)
        i (s.grid.firstFace y) := by
    filter_upwards [h₅,ae_restrict_of_ae h₆] with z hz hz'
    have eq : combined h (direction v) d.response z =
        fun k => velocity h (direction v) U k z := by
      funext k
      unfold combined velocity
      rw [hz' k]
    rw [← eq]
    exact hz
  intro g hg hg₀ L hl hl'
  obtain ⟨h₈,h₉⟩ := hc hf g hg hg₀ hl hl'
  have heq' := Filter.EventuallyEq.fun_comp heq (sizeKernel (h.contact p.bound p.arc))
  have heq' := Filter.EventuallyEq.mul (Filter.EventuallyEq.rfl (f:=g)) heq'
  exact ⟨h₈.congr heq'.symm,(integral_congr_ae heq').trans_le h₉⟩

end Sparse


end Gauge.Shot
end Critical.Shield.Method.Vary
