import Critical.OriginLocalTape

/-! Any measurable statistic of the locally patched sequence,
including pointwise limits of difference quotients, inherits
the separation property. -/
noncomputable section
namespace Critical.Shield.Method.Paths
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open scoped FixedMass ContinuousMap InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 440000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N τ n : ℝ} {s : Setup β}
  (m : Method s) (r : Mesh s N τ)
  (i : ℕ → Cutoff) {j : ℕ} {D R : ℝ} 

local notation "μ" => (Seed.product P : Measure (ℕ → Ω))

 
private theorem factor_set {X Y : Type} [MeasurableSpace X] [StandardBorelSpace X]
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


def patch (x : UnitTorus) (R ρ : ℝ) (u : ℕ → Tape j) :=
  fun n => Alarm.splice x R ρ (u n)

theorem patch_meas (x : UnitTorus) (R ρ : ℝ) :
    Measurable (patch (j:=j) x R ρ) :=
  measurable_pi_lambda _ fun n => (Alarm.measurable_splice _ _ _).comp (measurable_pi_apply n)

theorem patch_independent (hj : j < r.k) (x y : UnitTorus) {ρ : ℝ}
    (hr : 0 ≤ R) (hρ : 0 < ρ)
    (hu : ∀ n, m.padding φ (i n) r j ≤ D) (hd : 2*(R+ρ+D) < dist x y) :
    IndepFun (patch x R ρ ∘ samples W φ m r i j)
      (patch y R ρ ∘ samples W φ m r i j) μ := by
  let T := samples W φ m r i j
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
    obtain ⟨V,hV,h'⟩ := factor_set (restriction_meas (j:=j) E) (patch_meas z R ρ hs)
      (fun a b hab ha => show patch z R ρ b ∈ S from by
        have hp : patch z R ρ a = patch z R ρ b :=
          funext fun n => Alarm.splice_congr hρ (fun l u hu' =>
            congrArg (fun f : RegionalNoiseSample E => f ⟨u,hu'⟩) (congrFun (congrFun hab l) n))
        rw [← hp]; exact ha)
    refine ⟨V,hV,?_⟩
    rw [Set.preimage_comp,h']
    rfl
  apply indepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro S F hs hf
  obtain ⟨U,hU,h₁⟩ := he x hs
  obtain ⟨V,hV,h₂⟩ := he y hf
  rw [h₁,h₂]
  exact (samples_independent W φ m r i hj x y (by positivity) hu hd).measure_inter_preimage_eq_mul
    _ _ hU hV

end Critical.Shield.Method.Paths
