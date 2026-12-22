import PaperAlignment.MajMehler

/-! The σ-algebra carried by one ball uses all noise types. -/
noncomputable section
namespace Critical.Majorant
open MeasureTheory Filter Set ProbabilityTheory Critical.Tangent.Even
open Critical.Tangent.Even.Pieces Critical.Shield.Alarm.OffBall PAM4D FixedMass
open scoped ENNReal Topology FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000

variable {Ω Λ Δ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace Δ]
  {P : ProbabilityMeasure Ω} {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {π : Measure Λ} {ξ : Measure Δ} [IsProbabilityMeasure ξ] [SFinite π]
  {p a b r ρ : ℝ} {F R : Pieces.Tape → ℝ} {Y : Λ → Pieces.Tape → ℝ}
local notation "μ" => tapeLaw W
local notation "ν" => (Seed.product P : Measure (ℕ → Ω))


def readBall (D : Set UnitTorus) (x : Pieces.Tape) (i : ℕ × RawTest D) : ℝ :=
  x i.1 i.2.val

def ballInfo (D : Set UnitTorus) : MeasurableSpace Pieces.Tape :=
  MeasurableSpace.comap (readBall D) inferInstance

theorem raw_ball (D : Set UnitTorus) :
    (rawInfo W D).space = (ballInfo D).comap (project W) := by
  rw [ballInfo,MeasurableSpace.comap_comp]
  rfl

theorem local_of_ball {D E : Set UnitTorus} (h : Measurable[ballInfo D] F) (hd : D ⊆ E) :
    Localized E F := by
  intro x y he
  have hx : readBall D x = readBall D y := by
    funext i
    apply he
    filter_upwards [i.2.property] with z hz
    exact fun hn => hz (fun hm => hn (hd hm))
  obtain ⟨s,_,hs⟩ := h (measurableSet_singleton (F x))
  have hm : x ∈ (readBall D) ⁻¹' s := by rw [hs]; exact rfl
  change readBall D x ∈ s at hm
  rw [hx] at hm
  change y ∈ (readBall D) ⁻¹' s at hm
  rw [hs] at hm
  exact Eq.symm hm

theorem ball_of_local {D : Set UnitTorus} (h : Localized D F) (hm : Measurable F) :
    Measurable[ballInfo D] F := by
  classical
  let Z (x : Pieces.Tape) : Pieces.Tape := fun j f =>
    if ∀ᵐ z ∂(volume : Measure UnitTorus), z ∉ D → f z = 0 then x j f else 0
  have he : F = F ∘ Z := by
    funext x
    apply h
    intro j f hf
    exact (if_pos hf).symm
  have hz : @Measurable _ _ (ballInfo D) (inferInstance : MeasurableSpace Pieces.Tape) Z := by
    letI : MeasurableSpace Pieces.Tape := ballInfo D
    have hu : Measurable (readBall D) := Measurable.of_comap_le le_rfl
    refine measurable_pi_lambda _ fun j => measurable_pi_lambda _ fun f => ?_
    by_cases hf : ∀ᵐ z ∂(volume : Measure UnitTorus), z ∉ D → f z = 0
    · simp only [Z,if_pos hf]
      exact (measurable_pi_apply (j,(⟨f,hf⟩ : RawTest D))).comp hu
    · simp only [Z,if_neg hf]
      exact measurable_const
  rw [he]
  exact hm.comp hz

theorem ball_iff {D : Set UnitTorus} (hm : Measurable F) :
    Measurable[ballInfo D] F ↔ Localized D F :=
  ⟨fun h => local_of_ball h (Set.Subset.refl _),fun h => ball_of_local h hm⟩

end Critical.Majorant
