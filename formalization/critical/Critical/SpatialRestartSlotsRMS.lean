import Critical.SpatialRestartSlotCost
import Critical.AnnulusFrozenAllowance


noncomputable section
namespace Critical.Tangent.Even.Pieces
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory
open Critical.Shield.Alarm.OffBall
open PAM4D FixedMass
open scoped FixedMass
local instance spatialRestartSlotsRMSUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩


variable {Ω Γ : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [mΓ : MeasurableSpace Γ]
    {P : ProbabilityMeasure Ω} (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    {ρ a b r e : ℝ} {Y : Γ → (ℕ → Ω) → ℝ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


variable {W}


set_option maxHeartbeats 230000
variable {π : Measure Γ} [IsFiniteMeasure π]

/-- Project the individual spatial readings and split by the centers they
actually use. The number of centers multiplies the local moment costs, but
does not enter the error budget for the conditional projection. -/
theorem Slotted.rms (h : Slotted W ρ a b r Y) [Nonempty Γ]
    (s : Finset (Fin h.n)) (hs : ∀ᵐ t ∂π, h.key t ∈ s) :
    Allowance W ρ 128 (fun z => spatialRMS π (fun t => Y t z))
      (s.card*(Real.sqrt (π.real univ)*a)) (s.card*(Real.sqrt (π.real univ)*b)) 0
      (Real.sqrt (π.real univ)*r) := by
  obtain ⟨G,hm,hl,ha,hb,hc⟩ := h.saved
  let F (i : Fin h.n) (z : Tape) :=
    spatialRMS π ({t | h.key t = i}.indicator (fun t => G t z))
  let C (t : Γ) (z : ℕ → Ω) := Y t z - G t (project W z)
  have he : Measurable (Function.uncurry C) := h.joint.sub
    (hm.comp (measurable_fst.prodMk ((project_meas W).comp measurable_snd)))
  let t₀ := Classical.arbitrary Γ
  refine ⟨fun z => ∑ i ∈ s, F i z,fun z => spatialRMS π (fun t => C t z),?_,?_,?_⟩
  · have hh i := spatialRMS_key (π:=π) h.center h.key h.key_meas hm hl ha hb
      (ha t₀).pos (hb t₀).pos i
    have hu := weighted (W:=W) (ρ:=ρ) (a:=Real.sqrt (π.real univ)*a)
      (b:=Real.sqrt (π.real univ)*b) (r:=0) (by decide : (128:ℕ) ≠ 0) s (fun _ => 1) F
      (fun _ _ => zero_le_one) (fun i _ => by simpa only [one_mul] using hh i)
    simpa using hu
  · exact Bound.rms (F:=fun z : (ℕ → Ω) × Γ => C z.2 z.1) (ρ:=π) (p:=64)
      (by decide) (hc t₀).pos (he.comp measurable_swap).aestronglyMeasurable hc
  have hh (i : Fin h.n) : MeasurableSet {t | h.key t = i} :=
    h.key_meas (measurableSet_singleton i)
  have hv := (project_law W).quasiMeasurePreserving.ae
    (spatialRMS_mem (π:=π) hm ha)
  filter_upwards [spatialRMS_mem (π:=π) h.joint h.low,hv] with z hz ht
  rw [Real.norm_of_nonneg (show 0 ≤ spatialRMS π (fun t => Y t z) from Real.sqrt_nonneg _)]
  exact (spatialRMS_split s h.key hs hh hz ht).trans (add_le_add (le_abs_self _) (le_abs_self _))

end Critical.Tangent.Even.Pieces
