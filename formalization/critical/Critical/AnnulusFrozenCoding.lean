import Critical.AnnulusFrozenWeighted
import Critical.AnnulusProjectScan

noncomputable section
namespace Critical.Tangent.Even
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal
set_option maxHeartbeats 230000

variable {α V : Type} [m₀ : MeasurableSpace α] [NormedAddCommGroup V]
  {μ : Measure α} {p : ℕ} {f : α → V} {B C : ℝ} {E : Set α}

open Critical.Shield.Alarm.OffBall
open PAM4D FixedMass
open scoped FixedMass
local instance annulusFrozenCodingInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩


variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
    {ρ a b r c : ℝ} {X Y : (ℕ → Ω) → ℝ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

namespace Pieces

open Cylindrical

private def agreementSpace (μ : Measure α) (X Y : α → Tape) : MeasurableSpace Tape where
  MeasurableSet' S := ∀ᵐ z ∂μ, X z ∈ S ↔ Y z ∈ S
  measurableSet_empty := .of_forall fun _ => Iff.rfl
  measurableSet_compl _ h := h.mono fun _ hz => not_congr hz
  measurableSet_iUnion f h := by
    filter_upwards [ae_all_iff.mpr h] with z hz
    simp only [Set.mem_iUnion]
    exact exists_congr hz

/-- Coordinatewise equality almost surely suffices for every measurable
scalar observation, even though the family of coordinates is uncountable. -/
theorem coordinate_ae {X Y : α → Tape} {F : Tape → ℝ} (hf : Measurable F)
    (h : ∀ i f, ∀ᵐ z ∂μ, X z i f = Y z i f) :
    ∀ᵐ z ∂μ, F (X z) = F (Y z) := by
  have hh : (inferInstance : MeasurableSpace Tape) ≤ agreementSpace μ X Y := by
    unfold Tape
    simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
    refine iSup_le fun i => iSup_le fun f => ?_
    rintro s ⟨t,⟨u,_,rfl⟩,rfl⟩
    exact (h i f).mono fun _ hz => show _ ↔ _ from
      (congrArg (· ∈ u) hz).to_iff
  have he (r : ℚ) : ∀ᵐ z ∂μ, F (X z) < r ↔ F (Y z) < r :=
    hh _ (hf (measurableSet_Iio (a := (r:ℝ))))
  filter_upwards [ae_all_iff.mpr he] with z hz
  rcases lt_trichotomy (F (X z)) (F (Y z)) with ha|ha|ha
  · obtain ⟨q,hq,hl⟩ := exists_rat_btwn ha
    exact False.elim ((not_lt.mpr hl.le) ((hz q).mp hq))
  · exact ha
  obtain ⟨q,hq,hl⟩ := exists_rat_btwn ha
  exact False.elim ((not_lt.mpr hl.le) ((hz q).mpr hq))

namespace Reveal
open scoped ScoreNoise ContinuousMap
local instance annulusFrozenCodingSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annulusFrozenCodingBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

def firstSlots (n : ℕ) : Reveal where
  region i := if i < n then univ else ∅
  measured i := by split <;> simp

theorem prefix_part {n i : ℕ} (h : i < n) (f : RealTorusL2) :
    (firstSlots n).part i f = f := by
  apply (Local.supported_iff _ _).mp
  exact .of_forall fun x hn => False.elim (hn (by simp [firstSlots,h]))

theorem prefix_none {n i : ℕ} (h : ¬ i < n) (f : RealTorusL2) :
    (firstSlots n).part i f = 0 := by
  apply Lp.ext
  filter_upwards [(firstSlots n).part_inside i f,Lp.coeFn_zero ℝ 2
    (volume : Measure UnitTorus)] with x hx hh
  exact (hx (by simp [firstSlots,h])).trans hh.symm

def decode {n : ℕ} (j : Fin n → Channel) (y : Raw.Tape j) : Tape :=
  fun i f => if hi : i < n then Raw.recover f (y.2 ⟨i,hi⟩) else 0

theorem decode_meas {n : ℕ} (j : Fin n → Channel) : Measurable (decode j) := by
  refine measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun f => ?_
  by_cases hi : i < n
  · simp only [decode,dif_pos hi]
    have he : Measurable (fun x : Raw.Tape j => (f,x.2 ⟨i,hi⟩)) :=
      measurable_const.prodMk ((measurable_pi_apply _).comp measurable_snd)
    simpa only [Function.comp_def,Function.uncurry_def] using Raw.recover_measurable.comp he
  simp only [decode,dif_neg hi]
  exact measurable_const

theorem decode_ae (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    {n : ℕ} (j : Fin n → Channel) {F : Tape → ℝ} (hf : Measurable F) :
    ∀ᵐ z ∂ν₀, F (decode j (Raw.full W j z)) = F ((firstSlots n).front (project W z)) := by
  refine coordinate_ae (X := fun z => decode j (Raw.full W j z))
    (Y := fun z => (firstSlots n).front (project W z)) hf ?_
  intro i f
  by_cases hi : i < n
  · simp only [decode,dif_pos hi,front,prefix_part hi,Raw.full,Raw.source,project]
    have he := (Seed.projection P i).quasiMeasurePreserving.ae (Raw.recover_sample W f)
    with_reducible exact he
  simp only [decode,dif_neg hi,front,prefix_none hi,project]
  have h : ∀ᵐ z ∂(P : Measure Ω), W.evaluate 0 z = 0 := by
    simpa [Gauss.ofWhite] using (Gauss.ofWhite W).scalar 0 0
  have he := (Seed.projection P i).quasiMeasurePreserving.ae (h.mono fun _ hz => hz.symm)
  with_reducible exact he

end Reveal
end Pieces
end Critical.Tangent.Even
