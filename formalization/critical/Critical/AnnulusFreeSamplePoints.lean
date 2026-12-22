import Critical.AnnulusFreeSampleContinuity

noncomputable section
namespace Critical.Tangent.FreeSum
open Cylindrical.Channel
open MeasureTheory Metric FixedMass PAM4D Filter Topology Set
open scoped ENNReal FixedMass
local instance whirlPacketPointsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance whirlPacketPointsVolume :
    IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 630000

variable {Ω : Type*} {l : ℕ}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n L : ℕ} [NeZero n] {N θ ℓ C R g d₀ m ε : ℝ} {x : UnitTorus}
local notation "S" => UnitTorus × UnitTorus
local notation "σ" => (volume : Measure UnitTorus)
local notation "K" => UnitTorusOperator
local notation "π₀" => Measure.prod (σ) (σ)


variable {r : Regions UnitTorus μ} {H₀ s : Set Ω} {v : View n N θ}
    {w W c : ℝ} {F U : Ω → K} {Y : Ω → Directions l}




variable {B : ℝ}

/-- It suffices to obtain bounds at each individual pair. No joint
measurability in the choice of local probes is assumed. -/
def PointChecks (r : Regions UnitTorus μ) (x : UnitTorus) (w B : ℝ)
    (H₀ s : Set Ω) (v : View n N θ) (ℓ c ε : ℝ) (F U : Ω → K)
    (Y : Ω → Directions l) : Prop :=
  ∀ t ∈ closure (patch (1/(n:ℝ)) ℓ 0), ∃ p : Packet r x w B n l, p.tests H₀ s v ℓ c (ε/2) F U Y t

private theorem bill_three {ν : Measure Ω} {J J' K' : Ω → ℝ}
    (h : Bill ν (fun z => J' z-K' z) (ε/2/8))
    (h' : Bill ν (fun z => J z-J' z) (ε/16)) :
    Bill ν (fun z => J z-K' z) (ε/8) := by
  have hh := h'.add h
  simp only [sub_add_sub_cancel] at hh
  exact hh.mono (by linarith)

omit [IsProbabilityMeasure μ] in
theorem PointChecks.localSamples
    (p : PointChecks r x w B H₀ s v ℓ c ε F U Y)
    (hε : 0 < ε) (hℓ : 0 < ℓ)
    (hF : eLpNorm F 128 (μ.restrict s) < ∞) (hU : eLpNorm U 128 (μ.restrict s) < ∞)
    (hm : ∀ i, Measurable (fun z : (S) × Ω => v.localValue x (F z.2) i z.1))
    (hn : ∀ i, Measurable (fun z : (S) × Ω => v.localValue x (U z.2) i z.1)) :
    LocalSamples r x w B H₀ s v ℓ c ε F U Y := by
  intro t
  by_cases ht : t ∈ closure (patch (1/(n:ℝ)) ℓ 0)
  · obtain ⟨k,hk⟩ := p t ht
    refine ⟨k,?_⟩
    have hh : ∀ᶠ u in 𝓝 t, ∀ i, Bill (μ.restrict s)
        (fun z => (Measure.real (π₀) (patch (1/(n:ℝ)) ℓ 0))*v.localValue x (F z) i u-(Measure.real (π₀) (patch (1/(n:ℝ)) ℓ 0))*v.localValue x (F z) i t) (ε/16) :=
      eventually_all.mpr fun i => v.localValue_small hF x i t _ (hm i) (by positivity)
    have hg : ∀ᶠ u in 𝓝 t, ∀ i, Bill (μ.restrict s)
        (fun z => (Measure.real (π₀) (patch (1/(n:ℝ)) ℓ 0))*v.localValue x (U z) i u-(Measure.real (π₀) (patch (1/(n:ℝ)) ℓ 0))*v.localValue x (U z) i t) (ε/16) :=
      eventually_all.mpr fun i => v.localValue_small hU x i t _ (hn i) (by positivity)
    filter_upwards [hh,hg] with u hu hv
    exact fun _ i => ⟨bill_three (hk i).1 (hu i),bill_three (hk i).2 (hv i)⟩
  have h₀ : (0:UnitTorus × UnitTorus) ∈ (patch (1/(n:ℝ)) ℓ 0) := by
    have hpos : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
    exact ⟨mem_ball_self (by positivity),by simpa [core] using
      (show (0:ℝ) ≤ ℓ*(1/(n:ℝ)) by positivity)⟩
  obtain ⟨k,_⟩ := p 0 (subset_closure h₀)
  exact ⟨k,(isClosed_closure.isOpen_compl.eventually_mem ht).mono
    fun _ hu hu' => False.elim (hu (subset_closure hu'))⟩

end Critical.Tangent.FreeSum
