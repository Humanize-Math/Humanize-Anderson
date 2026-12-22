import Critical.BornTape

/-! The entire finite activation table can be read on the original samples without increasing the exceptional probability. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal
local instance earlierTapeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000

open Classical

private theorem matching_fibres {X Y T I : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace T] [Fintype I] {μ : Measure X} {ν : Measure Y}
    [IsFiniteMeasure ν] {f : X → T} {g : Y → T} (hf : Measurable f) (hg : Measurable g)
    (h : μ.map f = ν.map g) (R : I → Set T) (hR : ∀ i, MeasurableSet (R i)) (E : Set Y) :
    ∃ B : Set X, MeasurableSet B ∧ μ.real B ≤ ν.real E ∧
      ∀ x ∉ B, ∃ y ∉ E, ∀ i, f x ∈ R i ↔ g y ∈ R i := by
  let F (t : T) : Set I := {i | t ∈ R i}
  have hm (u : Set I) : MeasurableSet {t | F t = u} := by
    have hu : {t | F t = u} = ⋂ i : I, if i ∈ u then R i else (R i)ᶜ := by
      ext t
      simp only [Set.mem_setOf_eq,Set.ext_iff,Set.mem_iInter,F]
      exact forall_congr' fun i => by by_cases hi : i ∈ u <;> simp [hi]
    rw [hu]
    exact MeasurableSet.iInter fun i => by split_ifs; exacts [hR i,(hR i).compl]
  let D := ⋃ u : Set I, ⋃ (_ : ∃ y ∉ E, F (g y) = u), {t | F t = u}
  have hD : MeasurableSet D := MeasurableSet.iUnion fun u =>
    MeasurableSet.iUnion fun _ => hm u
  refine ⟨f ⁻¹' Dᶜ,hD.compl.preimage hf,?_,?_⟩
  · have hs : g ⁻¹' Dᶜ ⊆ E := by
      intro y hy
      by_contra hn
      exact hy (Set.mem_iUnion₂.mpr ⟨F (g y),⟨y,hn,rfl⟩,rfl⟩)
    have he : μ (f ⁻¹' Dᶜ) = ν (g ⁻¹' Dᶜ) := by
      rw [← Measure.map_apply hf hD.compl,h,Measure.map_apply hg hD.compl]
    rw [Measure.real,he]
    exact measureReal_mono hs
  intro x hx
  obtain ⟨u,⟨y,hy,hu⟩,ht⟩ := Set.mem_iUnion₂.mp (show f x ∈ D from not_not.mp hx)
  exact ⟨y,hy,Set.ext_iff.mp ((show F (f x) = u from ht).trans hu.symm)⟩

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) (i : Cutoff)
  {β N τ n : ℝ} {s : Setup β}
  (m : Method s) (r : Mesh s N τ)
  (B c : ℝ) (d : Kinetic) (a : RealAxis.HeatSymbol) (hn : 0 < n)


open Alarm.Mass Outer
local notation "π₀" => (Seed.product P : Measure (ℕ → Ω))



theorem match_masks (E : Set (Space Ω)) :
    ∃ D : Set (ℕ → Ω), MeasurableSet D ∧ (π₀).real D ≤ (supply P).real E ∧
      ∀ x ∉ D, ∃ y ∉ E, ∀ l < r.k, ∀ u, restore W x ∈ m.active W φ i r B c d a hn l u ↔
        y ∈ m.active W φ i r B c d a hn l u := by
  let I := (l : Fin r.k) × Fin (r.tiles l).n
  let T := Fin (r.k+2) → FieldSample
  let cut (l : Fin r.k) (t : T) (j : Fin (l.val+2)) :=
    t ⟨j.val,j.isLt.trans_le (Nat.add_le_add_right l.isLt.le _)⟩
  let R (v : I) := cut v.1 ⁻¹' m.event i r B c d a hn v.1 v.2
  have hm (v : I) : MeasurableSet (R v) := by
    have hh : Measurable (cut v.1) := measurable_pi_lambda _ fun _ => measurable_pi_apply _
    exact (m.event_measurable i r B c d a hn v.1 v.2).preimage hh
  have hh := m.data_measurable W φ i r r.k
  obtain ⟨D,hD,hp,hq⟩ := matching_fibres (hh.comp (restore_measurable W)) hh
    (m.restore_law W φ i r r.k) R hm E
  refine ⟨D,hD,hp,?_⟩
  intro x hx
  obtain ⟨y,hy,he⟩ := hq x hx
  refine ⟨y,hy,?_⟩
  intro l hl u
  rw [m.active_eq]
  exact he ⟨⟨l,hl⟩,u⟩

#print axioms match_masks

end Critical.Shield.Method