import Critical.RecordShift
import Critical.Trajectory

/-! Section 11. At a recorded scale, align the first law with the
second matrix by a finite sequence of real-axis comparisons. The
remaining mass displacement is an independent Gaussian translation.
The small endpoint error is split equally between the two steps. -/
noncomputable section
namespace Critical.Trajectory
open PAM4D FixedMass MeasureTheory Filter Topology Lifts
open scoped ENNReal FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 950000

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

def Alignment (N α e v : ℝ) (U V : Law) : Prop :=
  ∃ (L : ℝ) (p q : Record.Point N L), p.i = q.i ∧ p.G = q.G ∧
    RealAxis.Mesh U (p.law φ W) (e/2) ∧ V = q.law φ W ∧
    Reading α (e/2) (N^(1/4:ℝ)*(q.c-p.c)) v

variable {φ W}
theorem Alignment.translation {N α e v C : ℝ} {U V : Law} (h : Alignment φ W N α e v U V)
    (hC : 12*GaussianShift.peak ≤ C) (he : 0 ≤ e) :
    Translation N C α e v (dist (lawHomeo.symm U) (lawHomeo.symm V)) := by
  obtain ⟨_,p,q,hi,hG,hm,rfl,hr⟩ := h
  have trivial (ν : Law) : RealAxis.BLBound (ν : Measure Fourier) (ν : Measure Fourier) 0 :=
    fun _ _ _ _ => by rw [sub_self,abs_zero]
  have hl := p.translation q φ W hi hG hC (trivial (p.law φ W)) (trivial (q.law φ W)) hr
    (by simpa using (div_nonneg he (by norm_num : (0:ℝ) ≤ 2)))
  obtain ⟨δ,⟨f,hf,herr⟩,hd⟩ := hl
  refine ⟨δ,⟨f,hf,herr.trans (half_le_self he)⟩,?_⟩
  refine (dist_triangle _ (lawHomeo.symm (p.law φ W)) _).trans
    ((add_le_add hm.bound hd).trans ?_)
  linarith

variable {K : Type*} (d : Model K) (φ W) (u : ℝ)

/-- The only comparison between distinct laws needed in the small
coordinate regime is a mesh moving to a *common* matrix and coupling. -/
def Aligned [TopologicalSpace K] : Prop :=
  ∃ D : Scheme.Records K,
  ∀ (i i' : ℕ → Cutoff) (a a' : ℕ → ℝ) (m m' : ℝ),
    Tendsto i atTop (Cutoff.approach u) → Tendsto i' atTop (Cutoff.approach u) →
    Tendsto a atTop (𝓝 m) → Tendsto a' atTop (𝓝 m') →
    ∃ C η ρ κ c : ℝ, 0 < C ∧ 12*GaussianShift.peak ≤ C ∧
      0 < η ∧ η ≤ 1 / 2 ∧ 0 < ρ ∧ 0 < κ ∧ 0 < c ∧
    ∀ᶠ j in atTop, ∀ᶠ n in atTop,
      let S := scheme d φ W u
      let p := S.data (i n) (a n)
      let q := S.data (i' n) (a' n)
      let Y := D.coordinates.Y p q
      let G := fun k => D.G k (q k) - D.G k (p k)
      let v := S.delta p q
      let α := C/4 * scale j ^ (-ρ)
      let e := Real.exp (-2*c*scale j)
      Trace C η (i n).length (i n).y j (D.y j (p j)) (D.G j (p j)) ∧
      Trace C η (i' n).length (i' n).y j (D.y j (q j)) (D.G j (q j)) ∧
      Secant.Rectangle (scale j) (C * scale j ^ (-η) / 2)
        (C * Real.exp (-4*κ*scale j)/8) (Y j) (Y (j+1)) (G j) (G (j+1)) ∧
      (Secant.weight (scale j) (Y (j+1)) (G (j+1)) ≤ Real.exp (-κ*scale j/2) →
        Interface α e (v j) (v (j+1))) ∧
      (Secant.weight (scale j) (Y j) (G j) ≤ Real.exp (-κ*scale j/2) →
        Alignment φ W (scale j) α e (v j) (d.law j (p j)) (d.law j (q j)))

variable {d φ W u} [TopologicalSpace K]
theorem Aligned.lifts (h : Aligned φ W d u) :
    (scheme d φ W u).LiftComparison Cutoff.length Cutoff.y u := by
  obtain ⟨D,hD⟩ := h
  refine ⟨Cutoff.length_tendsto,?_,D,?_⟩
  · exact (Cutoff.tendsto_iff.mp
      (show Tendsto id (Cutoff.approach u) (Cutoff.approach u) from tendsto_id)).2
  intro i i' a a' m m' hi hi' ha ha'
  obtain ⟨C,η,ρ,κ,c,hC,hscale,hη,hs,hρ,hκ,hc,h⟩ := hD i i' a a' m m' hi hi' ha ha'
  refine ⟨C,η,ρ,κ,c,hC,hη,hs,hρ,hκ,hc,?_⟩
  filter_upwards [h] with j hj
  filter_upwards [hj] with n hn
  obtain ⟨hp,hq,hl,hr,ht⟩ := hn
  exact ⟨hp,hq,hl,hr,fun h => (ht h).translation hscale (Real.exp_pos _).le⟩

end Critical.Trajectory
