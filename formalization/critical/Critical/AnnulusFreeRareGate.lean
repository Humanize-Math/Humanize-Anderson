import Critical.AnnulusFreeRareLanes
noncomputable section
namespace Critical.Shield.Alarm.OffBall
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method
open scoped FixedMass Topology
local instance annularRareGateFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 470000
set_option synthInstance.maxHeartbeats 92000

variable {β κ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {A : Set (Space Ω)}


local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open Set Tangent.Even.Pieces

def rawFill {α : Type} [MeasurableSpace α] (μ : Measure α) (m : MeasurableSpace α) :
    MeasurableSpace α where
  MeasurableSet' A := ∃ B, MeasurableSet[m] B ∧ A =ᵐ[μ] B
  measurableSet_empty := ⟨∅,@MeasurableSet.empty α (m),Filter.EventuallyEq.rfl⟩
  measurableSet_compl := by
    rintro A ⟨B,hB,he⟩
    refine ⟨Bᶜ,hB.compl,?_⟩
    filter_upwards [he] with z hz
    exact congrArg Not hz
  measurableSet_iUnion := by
    intro A h
    choose B hB he using h
    refine ⟨⋃ i, B i,MeasurableSet.iUnion hB,?_⟩
    filter_upwards [ae_all_iff.mpr he] with z hz
    apply propext
    change z ∈ (⋃ i, A i) ↔ z ∈ (⋃ i, B i)
    simp only [mem_iUnion]
    exact exists_congr fun i => iff_of_eq (hz i)


theorem rawVersion {α E : Type} {m : MeasurableSpace α} [MeasurableSpace α] [MeasurableSpace E]
    {μ : Measure α} {f g : α → E}
    (h : Measurable[m] f) (he : g =ᵐ[μ] f) : Measurable[rawFill μ m] g := by
  intro A hA
  refine ⟨f ⁻¹' A,h hA,?_⟩
  filter_upwards [he] with z hz
  exact congrArg A hz

def rawCut {R : Set UnitTorus} (h : MeasurableSet R) (u : RealTorusL2) : RealTorusL2 :=
  (MemLp.indicator h (Lp.memLp u)).toLp _

theorem rawCut_eq {R : Set UnitTorus} (h : MeasurableSet R) (u : RealTorusL2) :
    ⇑(rawCut h u) =ᵐ[(volume : Measure UnitTorus)] R.indicator u :=
  (MemLp.indicator h (Lp.memLp u)).coeFn_toLp

theorem rawCut_off {R : Set UnitTorus} (h : MeasurableSet R) (u : RealTorusL2) :
    ∀ᵐ x ∂(volume : Measure UnitTorus), x ∉ R → rawCut h u x = 0 := by
  filter_upwards [rawCut_eq h u] with x hx he
  rw [hx,indicator_of_not_mem he]

theorem rawCut_fix {R : Set UnitTorus} (h : MeasurableSet R) {u : RealTorusL2}
    (hu : ∀ᵐ x ∂(volume : Measure UnitTorus), x ∉ R → u x = 0) : rawCut h u = u := by
  apply Lp.ext
  filter_upwards [rawCut_eq h u,hu] with x hx he
  rw [hx]
  by_cases h : x ∈ R
  · rw [indicator_of_mem h]
  rw [indicator_of_not_mem h,he h]

theorem rawCut_sum {R : Set UnitTorus} (h : MeasurableSet R) (u : RealTorusL2) :
    rawCut h u + rawCut h.compl u = u := by
  apply Lp.ext
  filter_upwards [rawCut_eq h u, rawCut_eq h.compl u,
    Lp.coeFn_add (rawCut h u) (rawCut h.compl u)] with x hx he hh
  rw [hh,Pi.add_apply,hx,he]
  by_cases h : x ∈ R <;> simp [h]

structure LaneMatch (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (R : ℕ → Set UnitTorus) (I : RawInfo Ω) : Prop where
  measured : ∀ l, MeasurableSet (R l)
  read : ∀ (l : ℕ) (u : RealTorusL2), (∀ᵐ x ∂(volume : Measure UnitTorus), x ∉ R l → u x = 0) →
    Measurable[rawFill ν₀ I.space] (fun z : ℕ → Ω => W.evaluate u (z l))
  local_law : I.space ≤ rawFill ν₀ (MeasurableSpace.comap (lane W fun l => rawCut (measured l)) inferInstance)

theorem rawPi {α ι : Type} (m : MeasurableSpace α) (g : α → ι → ℝ)
    (hg : ∀ i, Measurable[m] (fun z => g z i)) : Measurable[m] g := by
  letI : MeasurableSpace α := m
  exact measurable_pi_lambda _ hg

theorem LaneMatch.transfer [StandardBorelSpace Ω] {I : RawInfo Ω}
    {R : ℕ → Set UnitTorus} (h : LaneMatch W R I)
    {S D : Set (ℕ → Ω)} (hS : MeasurableSet S) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {U : Set UnitTorus}
    (hp : ∀ B, MeasurableSet[(rawInfo W U).space] B →
      (ν₀).real (S ∩ B) ≤ a * (ν₀).real B + b)
    (hd : MeasurableSet[(rawInfo W U).space] D) :
    (Twin.law ν₀ I.le).real (S ×ˢ D) ≤ a * (ν₀).real D + b := by
  let f (l : ℕ) := rawCut (h.measured l)
  let g (l : ℕ) (u : RawTest U) := rawCut (h.measured l).compl u.1
  let F := lane W (fun l (u : RawTest U) => f l u.1)
  let Y := lane W g
  have hint := lane_indep W f g R (fun l u => rawCut_off _ _) (fun l u => rawCut_off _ _)
  have he : Measurable[(rawInfo W U).space] F := by
    letI : MeasurableSpace (ℕ → Ω) := (rawInfo W U).space
    refine measurable_pi_lambda _ fun i => raw_test_measurable W i.1 (f:=f i.1 i.2.1) ?_
    filter_upwards [rawCut_eq (h.measured i.1) i.2.1,i.2.property] with y hy h₁ h₂
    by_cases h' : y ∈ R i.1 <;> simp [f,hy,h',h₁ h₂]
  have he' : Measurable[rawFill (ν₀) I.space] F := by
    letI : MeasurableSpace (ℕ → Ω) := rawFill (ν₀) I.space
    exact measurable_pi_lambda _ fun i => h.read i.1 (f i.1 i.2.1) (rawCut_off _ _)
  let J : RawInfo Ω := ⟨MeasurableSpace.comap (fun z => (F z,Y z)) inferInstance,
    ((lane_meas _ _).prodMk (lane_meas _ _)).comap_le⟩
  have hu : Measurable[J.space] (fun z => (F z,Y z)) := Measurable.of_comap_le le_rfl
  have hU : (rawInfo W U).space ≤ rawFill (ν₀) J.space := by
    refine (rawPi _ (rawRead W U) fun i => ?_).comap_le
    refine rawVersion (((measurable_pi_apply i).comp hu.fst).add ((measurable_pi_apply i).comp hu.snd)) ?_
    have ht := whiteNoise_ae_evaluate_add (Seed.copy W i.1)
      (rawCut (h.measured i.1) i.2.1) (rawCut (h.measured i.1).compl i.2.1)
    rw [rawCut_sum] at ht
    exact ht.symm
  obtain ⟨_,⟨Z,hZ,rfl⟩,hD⟩ := hU _ hd
  refine Twin.split_price I.le hS (lane_meas _ _) (lane_meas _ _)
    (fun _ hb => he' hb) ?_ ha hb (fun _ hB => hp _ (he hB))
    ((rawInfo W U).le _ hd) hZ hD
  intro C hC A hA
  obtain ⟨A',hA',ha'⟩ := h.local_law _ hA
  have heq : (A ∩ Y ⁻¹' C : Set (ℕ → Ω)) =ᵐ[ν₀] (A' ∩ Y ⁻¹' C : Set (ℕ → Ω)) := by
    filter_upwards [ha'] with z hz
    exact congrArg (· ∧ z ∈ Y ⁻¹' C) hz
  rw [measure_congr heq,measure_congr ha']
  obtain ⟨_,he⟩ := (hint A' (Y ⁻¹' C) hA' ⟨C,hC,rfl⟩).exists
  exact he

end Critical.Shield.Alarm.OffBall
