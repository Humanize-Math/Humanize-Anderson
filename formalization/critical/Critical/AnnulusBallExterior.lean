import Critical.AnnulusBallRaw

noncomputable section
namespace Critical.Shield.Alarm.OffBall
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method
open scoped FixedMass Topology
local instance annularExteriorFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 470000
set_option synthInstance.maxHeartbeats 92000

variable {β κ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {A : Set (Space Ω)}


local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

open scoped ContinuousMap
private theorem restriction {j : ℕ} {A : Set UnitTorus} (ha : IsCompact A)
    {S : Set (Tape j)} (hs : MeasurableSet S)
    (hu : ∀ u v : Tape j, (∀ a, ∀ x ∈ A, (u a x).re = (v a x).re) → u ∈ S → v ∈ S) :
    ∃ T : Set (Fin (j+2) → RegionalNoiseSample A), MeasurableSet T ∧ S = parts A ⁻¹' T := by
  letI := isCompact_iff_compactSpace.mp ha
  letI : BorelSpace FieldSample := ⟨rfl⟩
  letI : PolishSpace FieldSample := inferInstance
  letI : BorelSpace (Tape j) := inferInstance
  letI : PolishSpace (Tape j) := inferInstance
  let f := parts (d := j+2) A
  have hf : Measurable f := parts_measurable A
  have hd : Disjoint (f '' S) (f '' Sᶜ) := by
    refine Set.disjoint_left.mpr ?_
    rintro z ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    exact hy (hu x y (fun a z hz => congrArg
      (fun p : RegionalNoiseSample A => p (⟨z,hz⟩ : A)) (congrFun he.symm a)) hx)
  obtain ⟨T,ht,hc,hm⟩ :=
    (hs.analyticSet_image hf).measurablySeparable (hs.compl.analyticSet_image hf) hd
  refine ⟨T,hm,Set.Subset.antisymm (fun x hx => ht (Set.mem_image_of_mem _ hx)) ?_⟩
  intro x hx
  exact Classical.byContradiction fun hn => Set.disjoint_left.mp hc
    (Set.mem_image_of_mem f (show x ∈ Sᶜ from hn)) hx


theorem raw_part (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (i : Cutoff)
    {N τ : ℝ} {s : Setup β}
    (m : Method s) (r : Mesh s N τ) {j : ℕ} (hj : j < r.k) {U E : Set UnitTorus}
    (hE : IsCompact E) (h : ∀ x ∈ E, Metric.closedBall x (m.padding φ i r j) ⊆ U) :
    ∃ p : (ℕ × RawTest U → ℝ) → Fin (j+2) → RegionalNoiseSample E, Measurable p ∧
      p ∘ rawRead W U =ᵐ[ν₀] (fun z => parts E (m.data W φ i r j (restore W z))) := by
  letI := isCompact_iff_compactSpace.mp hE
  by_cases hn : Nonempty E
  · letI := hn
    let x := TopologicalSpace.denseSeq E
    let f (k : Fin (j+2)) (a : ℕ) := (m.probeAt φ k.val).test
      (scaleAt_pos i r k.val) (x a).val
    have hu (k : Fin (j+2)) (a : ℕ) :
        ∀ᵐ z ∂(volume : Measure UnitTorus), z ∉ U → f k a z = 0 := by
      have hh := (m.probeAt φ k.val).test_zero_outside_enlargedBall (scaleAt_pos i r k.val)
        (x a).val 0 (Metric.mem_closedBall_self (x := (x a).val) le_rfl)
      rw [zero_add] at hh
      exact hh.mono fun _ hy hz => hy (fun ht => hz (h _ (x a).property
        (Metric.closedBall_subset_closedBall (m.scaleAt_bound φ i r j hj k) ht)))
    let g (k : Fin (j+2)) (a : ℕ) : ℕ × RawTest U := (k.val,⟨f k a,hu k a⟩)
    choose p hp hev using fun k : Fin (j+2) => (m.probeAt φ k.val).exists_regionalSample_from_dense_probes
      (Seed.copy W k.val) (scaleAt_pos i r k.val) E
    refine ⟨fun z k => p k (fun a => z (g k a)),?_,?_⟩
    · exact measurable_pi_lambda _ fun k => (hp k).comp
        (measurable_pi_lambda _ fun a => measurable_pi_apply (g k a))
    filter_upwards [ae_all_iff.mpr hev] with z hz
    funext k
    have he : m.data W φ i r j (restore W z) k =
        (m.probeAt φ k.val).sample (Seed.copy W k.val) (scaleAt i r k.val) z := by
      change m.entry W φ i r k.val (restore W z) = _
      rcases k with ⟨_|k,hk⟩
      · exact restore_field W φ i z
      · rfl
    change p k (fun a => rawRead W U z (g k a)) = part E _
    rw [he]
    exact hz k
  · exact ⟨fun _ => 0,measurable_const,ae_of_all _ fun _ =>
      funext fun _ => ContinuousMap.ext fun x => (hn ⟨x⟩).elim⟩

theorem raw_remote (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (i : Cutoff)
    {N τ : ℝ} {s : Setup β}
    (m : Method s) (r : Mesh s N τ) {j : ℕ} (hj : j < r.k) {U V E : Set UnitTorus}
    (hE : IsCompact E) (h : ∀ x ∈ E, Metric.closedBall x (m.padding φ i r j) ⊆ V)
    (hd : Disjoint U V) {X : Set (ℕ → Ω)}
    (hx : MeasurableSet[(rawInfo W U).space] X) (ha : m.localized W φ i r j E A) :
    IndepSet X (restore W ⁻¹' A) ν₀ := by
  obtain ⟨p,hp,he⟩ := raw_part W φ i m r hj hE h
  obtain ⟨S,hs,rfl,hl⟩ := ha
  obtain ⟨T,ht,rfl⟩ := restriction hE hs hl
  obtain ⟨G,hg,rfl⟩ := hx
  have hh := ((rawRead_indep W hd).comp measurable_id hp).congr
    (Filter.EventuallyEq.rfl) he
  have hm := (parts_measurable (d := j+2) E).comp
    ((m.data_measurable W φ i r j).comp (restore_measurable W))
  exact (indepFun_iff_indepSet_preimage (rawRead_measurable W U) hm).mp hh _ _ hg ht

theorem raw_separate (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (v : Visit (law P : Measure (Space Ω)) scope) (y : UnitTorus)
    (hκ : 0 < κ) (hp : m.padding φ v.p.i v.p.r 0 ≤ κ*v.radius) {R : ℝ}
    (hR : R ≤ κ*v.radius) :
    Separate W φ v κ (rawInfo W (Metric.closedBall y R)) := by
  refine ⟨y,hκ,hp,?_⟩
  intro X hx k hk u hu hu' E hE
  refine raw_remote W φ v.p.i m v.p.r (hk.trans_lt v.inside)
    Metric.isOpen_ball.isClosed_compl.isCompact (V := (Metric.closedBall y R)ᶜ)
    ?_ disjoint_compl_right hx hE
  intro x hx t ht ht'
  apply hx
  apply Metric.mem_ball.mpr
  have h₀ : dist x t ≤ u := (dist_comm _ _).trans_le ((Metric.mem_closedBall.mp ht).trans hu')
  have h₁ : dist t y ≤ R := Metric.mem_closedBall.mp ht'
  linarith only [dist_triangle x t y,h₀,h₁,hR,hu,mul_pos hκ v.radius_pos]

end Critical.Shield.Alarm.OffBall

