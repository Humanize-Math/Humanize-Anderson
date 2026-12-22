import Critical.TangentThirdTape

noncomputable section
namespace Critical.Shield.Method.Paths
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open scoped FixedMass ContinuousMap InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 440000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : ℕ → UnitTorusMollifier)
  {β N τ n : ℝ} {s : Setup β}
  (m : Method s) (r : Mesh s N τ)
  (i : ℕ → Cutoff) {j : ℕ} {ε : ℕ → ℝ} {D R : ℝ} 

local notation "μ" => (Seed.product P : Measure (ℕ → Ω))

private theorem factor_triple {X Y : Type} [MeasurableSpace X] [StandardBorelSpace X]
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {f : X → Y} (hf : Measurable f) {S : Set X} (hs : MeasurableSet S)
    (hu : ∀ x y, f x = f y → x ∈ S → y ∈ S) :
    ∃ T : Set Y, MeasurableSet T ∧ S = f ⁻¹' T := by
  have hd : Disjoint (f '' S) (f '' Sᶜ) := by
    refine Set.disjoint_left.mpr ?_
    rintro z ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    exact hy (hu x y he.symm hx)
  obtain ⟨T,ht,hc,hm⟩ :=
    (hs.analyticSet_image hf).measurablySeparable (hs.compl.analyticSet_image hf) hd
  refine ⟨T,hm,Set.Subset.antisymm (fun x hx => ht (Set.mem_image_of_mem _ hx)) ?_⟩
  exact fun x hx => by
    by_contra hn
    exact Set.disjoint_left.mp hc (Set.mem_image_of_mem f (Set.mem_compl hn)) hx


theorem patched_three (hj : j < r.k) (x y z : UnitTorus) {ρ : ℝ}
    (hr : 0 ≤ R) (hρ : 0 < ρ)
    (hu : ∀ n, m.padding (φ n) (i n) r j ≤ D) (hd : 2*(R+ρ+D) < dist x y)
    (hd' : 2*(R+ρ+D) < dist x z) :
    IndepFun (patch x R ρ ∘ mixed W φ m r i j)
      (fun u => (patch y R ρ (mixed W φ m r i j u),patch z R ρ (mixed W φ m r i j u))) μ := by
  let T := mixed W φ m r i j
  have he (z) {S : Set (ℕ → Tape j)} (hs : MeasurableSet S) :
      ∃ V : Set (Fin (j+2) → ℕ → RegionalNoiseSample (testing (R+ρ) z)),
      MeasurableSet V ∧ (patch z R ρ ∘ T) ⁻¹' S =
        (restriction (testing (R+ρ) z) ∘ T) ⁻¹' V := by
    let E := testing (R+ρ) z
    letI : CompactSpace E := isCompact_iff_compactSpace.mp Metric.isClosed_closedBall.isCompact
    letI : BorelSpace FieldSample := ⟨rfl⟩
    letI : PolishSpace FieldSample := inferInstance
    letI : BorelSpace (Tape j) := inferInstance
    letI : PolishSpace (Tape j) := inferInstance
    letI : BorelSpace (ℕ → Tape j) := inferInstance
    letI : PolishSpace (ℕ → Tape j) := inferInstance
    obtain ⟨V,hV,h'⟩ := factor_triple (restriction_meas (j:=j) E) (patch_meas z R ρ hs)
      (fun a b hab ha => show patch z R ρ b ∈ S from by
        have hp : patch z R ρ a = patch z R ρ b :=
          funext fun n => Alarm.splice_congr hρ (fun l u hu' =>
            congrArg (fun f : RegionalNoiseSample E => f ⟨u,hu'⟩) (congrFun (congrFun hab l) n))
        rw [← hp]; exact ha)
    refine ⟨V,hV,?_⟩
    rw [Set.preimage_comp,h']
    rfl

  have hi := mixed_three W φ m r i hj x y z (by positivity : 0 ≤ R+ρ) hu hd hd'
  unfold IndepFun at hi ⊢
  refine indep_of_indep_of_le_right (indep_of_indep_of_le_left hi ?_) ?_
  · apply Measurable.comap_le
    intro S hS
    obtain ⟨V,hV,h'⟩ := he x hS
    exact ⟨V,hV,h'.symm⟩
  apply Measurable.comap_le
  apply Measurable.prod
  · intro S hS
    obtain ⟨V,hV,h'⟩ := he y hS
    exact ⟨Prod.fst ⁻¹' V,measurable_fst hV,h'.symm⟩
  · intro S hS
    obtain ⟨V,hV,h'⟩ := he z hS
    exact ⟨Prod.snd ⁻¹' V,measurable_snd hV,h'.symm⟩

end Critical.Shield.Method.Paths
