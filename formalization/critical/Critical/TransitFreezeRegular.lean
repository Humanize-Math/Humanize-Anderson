import Critical.TransitFreezeTracks

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitFreezeRegularInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A c y t : ℝ} {i j : ℕ}
open Trajectory (direction stateBox LocalRay NearLip activeStrip)
open RealAxis (Controlled LawSteps)
local notation "Input" => ℝ × State × State
variable {C α Z : ℝ}


namespace Gauge
variable {w u v : Input} {θ : ℕ → ℝ} {a b : ℕ → Input}
  {s : Gauge W φ m B A}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open Tangent
namespace Shot
variable (p : s.Shot y) (σ : ℝ) (f : Fourier → ℝ)

theorem still_eq (h : s.Room w) (z : ℕ → Ω) :
    p.stillObserved σ f w z = f (Lens.image ((h.seen p.bound p.arc).atDamping σ z)) := by
  rw [stillObserved,dif_pos h]

variable {σ f}

theorem integrable_still (σ : ℝ) (hf : Controlled Z f) (w : Input) :
    Integrable (p.stillObserved σ f w) ν₀ := by
  by_cases h : s.Room w
  · have hh : Integrable (fun z => f (Lens.image ((h.seen p.bound p.arc).atDamping σ z))) ν₀ :=
      (integrable_const (1:ℝ)).mono'
        (hf.continuous.measurable.comp (Lens.image.continuous.measurable.comp
          ((h.seen p.bound p.arc).atDamping_measurable σ))).aestronglyMeasurable
        (.of_forall fun z => by rw [Real.norm_eq_abs]; exact hf.bound _)
    exact hh.congr (.of_forall fun z => (p.still_eq σ f h z).symm)
  exact (integrable_const (0:ℝ)).congr (.of_forall fun z => by rw [stillObserved,dif_neg h])

theorem average_still (g : s.Shot (-Critical.Budget.a*Z))
    (hf : Controlled Z f) (h : s.Room w) :
    s.still Z f w = ∫ z, g.stillObserved (Lens.dampRate Z) f w z ∂ν₀ := by
  simp_rw [g.still_eq _ _ h]
  exact h.still_read g.bound g.arc hf

theorem pinned_eq (hσ : 0 < σ) (h : s.Room w) (z : ℕ → Ω) :
    p.stillObserved σ f w z =
      Lens.pinnedTest (-y) σ f (Lens.triple (h.contact p.bound p.arc) z) := by
  have he : (h.seen p.bound p.arc).atDamping σ z =
      Lens.terminal (-y) σ (Lens.triple (h.contact p.bound p.arc) z) :=
    (Lens.terminal_damp (h.contact p.bound p.arc) z h.near q.short hσ).2
  rw [p.still_eq σ f h,Lens.pinnedTest,he]

theorem regular_still {E : Set (ℕ → Ω)} {D : (ℕ → Ω) → Operator}
    (hσ : 0 < σ) (hf : Controlled Z f)
    (hw : ∀ᶠ u in 𝓝 w, s.Room u)
    (hd : s.Differential (s.grid.firstFace y) w v E D)
    (a : ℕ → Input × ℝ) (ha : Tendsto a atTop (offsets w)) :
    ∀ᵐ z ∂(ν₀).restrict E, Tendsto (fun n => Tangent.change (p.stillObserved σ f) v (a n) z) atTop
      (𝓝 (p.stillJet σ f hw.self_of_nhds v D z)) := by
  have hb : Tendsto (fun n => (a n).1) atTop (𝓝 w) := offsets_base.comp ha
  have hm : Tendsto (fun n => (a n).1+(a n).2 • v) atTop (𝓝 w) := (offsets_move v).comp ha
  have ht : Tendsto (fun n => (a n).2) atTop (𝓝 0) :=
    (continuous_snd.tendsto (w,(0:ℝ))).comp (ha.mono_right nhdsWithin_le_nhds)
  have hn : ∀ᶠ n in atTop, (a n).2 ≠ 0 := ha.eventually self_mem_nhdsWithin
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((hm.eventually hw).and (hb.eventually hw))
  let l (n : ℕ) := n+N
  have hl : Tendsto l atTop atTop := tendsto_add_atTop_nat N
  let b (n : ℕ) := (a (l n)).1
  let θ (n : ℕ) := (a (l n)).2
  have hx (n : ℕ) : s.Room (b n+θ n • v) := (hN (l n) (Nat.le_add_left _ _)).1
  have hy (n : ℕ) : s.Room (b n) := (hN (l n) (Nat.le_add_left _ _)).2
  have ch : Chord θ (fun n => b n+θ n • v) b w v :=
    Chord.directional v (hl.eventually hn) (ht.comp hl) (hb.comp hl)
  filter_upwards [hd a ha,ae_restrict_of_ae (continuous_seq p.bound hw hb),
    ae_restrict_of_ae (continuous_seq p.bound hw hm)] with z hz h₁ h₂
  have he := triple_chord hw.self_of_nhds p.bound p.arc z hx hy ch (D := D z)
    ⟨ch.ne,h₂.comp hl,h₁.comp hl,hz.comp hl⟩
  have hs : ContDiffAt ℝ 1 (Lens.pinnedTest (-y) σ f)
      (Lens.triple (hw.self_of_nhds.contact p.bound p.arc) z) :=
    Lens.pinned_smooth (hw.self_of_nhds.contact p.bound p.arc) z hw.self_of_nhds.near q.short hσ hf
  have hh := he.map (hs.hasStrictFDerivAt le_rfl)
  apply (tendsto_add_atTop_iff_nat N).mp
  apply hh.vel.congr
  intro n
  change _ = (p.stillObserved σ f (b n+θ n • v) z - p.stillObserved σ f (b n) z) / θ n
  rw [p.pinned_eq hσ (hx n),p.pinned_eq hσ (hy n),div_eq_inv_mul]
  rfl

end Shot
end Gauge
end Critical.Shield.Method.Vary
