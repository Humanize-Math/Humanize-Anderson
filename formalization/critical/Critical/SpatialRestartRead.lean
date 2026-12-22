import Critical.AnnulusAtlasRestrict
import Critical.AnnulusGrid
import Critical.TangentSlotTwin

/-! A conditional copy made from a local Gaussian tape preserves each
white-noise test supported on the saved spatial region at its own level. -/
noncomputable section
namespace Critical.Tangent.Cylindrical.Local
open PAM4D FixedMass MeasureTheory ProbabilityTheory Metric
open scoped ScoreNoise NNReal FixedMass InnerProductSpace ContinuousMap
open Channel Even.Pieces
local instance restartReadFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance restartReadSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance restartReadBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
set_option maxHeartbeats 230000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {n : ℕ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

theorem Window.keep (w : Window n) (hw : w.OpenSlot) {u : Directions n} (hu : u ∈ w.space) :
    project (Window.includeNoise hw) u = u := by
  rw [Window.restrict_eq]
  exact PiLp.ext fun i => hu i

theorem Window.keep_one (w : Window n) (hw : w.OpenSlot) (i : Fin n) {u : RealTorusL2}
    (hu : Supported u (w.S i)) :
    project (Window.includeNoise hw) (oneSlot i u) = oneSlot i u := by
  refine w.keep hw (w.mem.mpr fun k => ?_)
  rw [oneSlot_apply]
  split
  · rename_i he
    subst k
    exact hu
  · filter_upwards [Lp.coeFn_zero (μ:=(volume : Measure UnitTorus)) (E:=ℝ) (p:=2)] with z hz
    exact fun _ => hz

theorem slot_read (i : Fin n) (u : RealTorusL2) :
    ∀ᵐ z ∂ν₀, (joint W n).read (oneSlot i u) z = W.evaluate u (z i) := by
  have hz : ∀ᵐ z ∂(P : Measure Ω), W.evaluate 0 z = 0 := by
    simpa [Gauss.ofWhite] using (Gauss.ofWhite W).scalar 0 0
  have he (k : Fin n) := (Seed.projection P k).quasiMeasurePreserving.ae hz
  filter_upwards [ae_all_iff.mpr he] with z h
  change (∑ k : Fin n, W.evaluate (oneSlot i u k) (z k)) = _
  rw [Finset.sum_eq_single i]
  · rw [oneSlot_apply,if_pos rfl]
  · intro j _ hj
    rw [oneSlot_apply,if_neg hj.symm]
    exact h j
  · simp

theorem Window.decode (a : Fin n → Channel) {w : Window n} (hw : w.OpenSlot) (i : Fin n)
    {u : RealTorusL2} (hu : Supported u (w.S i)) :
    ∀ᵐ z ∂ν₀, Raw.read a (oneSlot i u) (Raw.localField W a (Window.includeNoise hw) z) =
      W.evaluate u (z i) := by
  filter_upwards [Raw.read_local W a (Window.includeNoise hw) (oneSlot i u), slot_read W i u]
    with z he hh
  rw [he,w.keep_one hw i hu,hh]

variable [StandardBorelSpace Ω]

theorem Window.twin (a : Fin n → Channel) {w : Window n} (hw : w.OpenSlot) (i : Fin n)
    {u : RealTorusL2} (hu : Supported u (w.S i)) :
    ∀ᵐ z ∂Twin.law ν₀ (Raw.local_test W a (Window.includeNoise hw)).measured.comap_le,
      W.evaluate u (z.1 i) = W.evaluate u (z.2 i) := by
  let k := Window.includeNoise hw
  have hm := (Raw.local_test W a k).measured.comap_le
  have he := Window.decode W a hw i hu
  have hh := Twin.same (ν₀) hm ((Raw.read_measurable a (oneSlot i u)).comp
      ((fun _ hs => ⟨_,hs,rfl⟩) : Measurable[MeasurableSpace.comap (Raw.localField W a k) _]
        (Raw.localField W a k)))
  filter_upwards [(Twin.first (ν₀) hm).quasiMeasurePreserving.ae he,
    (Twin.second (ν₀) hm).quasiMeasurePreserving.ae he, hh] with z h₁ h₂ h₃
  exact h₁.symm.trans (h₃.trans h₂)

theorem GridPairs.twin_region {Γ I : Type} [MeasurableSpace Γ] {A : ℝ} (g : GridPairs Γ I A)
    (a : Fin (n+1) → Channel) (i : I) (t : Γ) {j : ℕ}
    (hj : j ≤ g.level i) (hn : j ≤ n) {u : RealTorusL2}
    (hu : Supported u (ball (g.center i t) (g.radius i))) :
    ∀ᵐ z ∂Twin.law ν₀ (Raw.local_test W a ((g.stencil n).region i t)).measured.comap_le,
      W.evaluate u (z.1 j) = W.evaluate u (z.2 j) := by
  refine Window.twin W a (tube_open n (g.level i) (g.center i t) (g.width i))
    ⟨j,Nat.lt_succ_of_le hn⟩ (u:=u) ?_
  simpa only [tube,if_pos hj] using hu

end Critical.Tangent.Cylindrical.Local
