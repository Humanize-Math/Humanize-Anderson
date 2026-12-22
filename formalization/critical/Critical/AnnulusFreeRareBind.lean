import Critical.AnnulusFreeRareGate
noncomputable section
namespace Critical.Tangent.Cylindrical.Local
open PAM4D FixedMass MeasureTheory ProbabilityTheory Metric
open scoped ScoreNoise NNReal FixedMass InnerProductSpace ContinuousMap
open Channel Even.Pieces
local instance rareBindFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance rareBindSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance rareBindBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
set_option maxHeartbeats 610000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {n : ℕ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

open Critical.Shield.Alarm.OffBall Filter

def Window.saved {n : ℕ} (a : Fin n → Channel) {w : Window n} (hw : w.OpenSlot) : RawInfo Ω :=
  ⟨MeasurableSpace.comap (Raw.localField W a (Window.includeNoise hw)) inferInstance,
    (Raw.local_test W a (Window.includeNoise hw)).measured.comap_le⟩

def Window.parts (w : Window n) (l : ℕ) := if h : l < n then w.S ⟨l,h⟩ else ∅

theorem Window.parts_measured (w : Window n) (l : ℕ) : MeasurableSet (w.parts l) := by
  unfold parts
  split
  · exact w.measured _
  exact MeasurableSet.empty

theorem Window.matches (a : Fin n → Channel) {w : Window n} (hw : w.OpenSlot) :
    LaneMatch W w.parts (Window.saved W a hw) := by
  refine ⟨w.parts_measured,?_,?_⟩
  · intro l u hu
    by_cases h : l < n
    · let i : Fin n := ⟨l,h⟩
      have hh : Supported u (w.S i) := by simpa only [parts,dif_pos h] using hu
      exact rawVersion ((Raw.read_measurable a (oneSlot i u)).comp
        (show Measurable[(Window.saved W a hw).space]
          (Raw.localField W a (Window.includeNoise hw)) from Measurable.of_comap_le le_rfl))
          (by filter_upwards [Window.decode W a hw i hh] with z hz; exact hz.symm)
    · have he : u = 0 := by
        apply Lp.ext
        filter_upwards [hu,Lp.coeFn_zero (μ:=(volume : Measure UnitTorus)) (E:=ℝ) (p:=2)] with y hy hz
        exact (hy (by simp [parts,h])).trans hz.symm
      subst u
      have hz : ∀ᵐ z ∂(P : Measure Ω), W.evaluate 0 z = 0 := by
        simpa [Gauss.ofWhite] using (Gauss.ofWhite W).scalar 0 0
      exact rawVersion measurable_const ((Seed.projection P l).quasiMeasurePreserving.ae hz)
  let k := Window.includeNoise hw
  let J : RawInfo Ω :=
    ⟨MeasurableSpace.comap (lane W fun l => rawCut (w.parts_measured l)) inferInstance,
      (lane_meas _ _).comap_le⟩
  have ht : Measurable[J.space] (lane W fun l => rawCut (w.parts_measured l)) :=
    Measurable.of_comap_le le_rfl
  have hl (i : Fin n) (u : RealTorusL2) (hu : Supported u (w.S i)) :
      Measurable[J.space] (fun z : ℕ → Ω => W.evaluate u (z i)) := by
    have hh := (measurable_pi_apply (i.val,u)).comp ht
    change Measurable[J.space] (fun z : ℕ → Ω =>
      W.evaluate (rawCut (w.parts_measured i.val) u) (z i)) at hh
    rwa [rawCut_fix _ (show ∀ᵐ x ∂(volume : Measure UnitTorus), x ∉ w.parts i.val → u x = 0 by
      simpa only [parts,dif_pos i.isLt] using hu)] at hh
  have hv : Measurable[rawFill (ν₀) J.space] (Raw.localField W a k) := by
    obtain ⟨ℓ,hℓ⟩ := Raw.atlas_separating (Raw.Tape a)
    apply hℓ.measurable_comp_iff.mp
    refine rawPi _ _ fun i => ?_
    let u := project k (probe (Raw.fullShift a) (ℓ i))
    have hh := (Raw.local_test W a k).linear (ℓ i)
    rw [Projection.local_probe,projection_probe] at hh
    refine rawVersion (f:=(joint W n).read u) ?_ (by filter_upwards [hh] with z hz; exact hz.symm)
    change Measurable[J.space] (fun z : ℕ → Ω => ∑ j : Fin n, W.evaluate (u j) (z j))
    exact Finset.measurable_sum _ fun j _ =>
      hl j _ (w.mem.mp (Window.include_mem hw _) j)
  exact hv.comap_le

end Critical.Tangent.Cylindrical.Local
