import PaperAlignment.WaveBareTensor
import PaperAlignment.WaveFinal

/-! Synchronize both changes of measurement with the physical clock.
The variance bound is requested only in the window forced by that clock.
All three estimates use the same section of the same record. -/
noncomputable section
namespace Critical
open PAM4D FixedMass MeasureTheory Filter Topology Readout
open scoped FixedMass
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 600000
set_option maxRecDepth 3000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}

namespace Trajectory.Chart.WaveRow
open FirstContact Single Shield Waves
variable {u : ℝ} {j : ℕ} (a : WaveRow φ W j u)

def KineticShift : Prop :=
  ∀ (i : ℕ → Cutoff) (b : ℕ → ℝ) (x : ℝ),
    Tendsto i atTop (Cutoff.approach u) → Tendsto b atTop (𝓝 x) →
    ∃ D δ : ℝ, 0 < δ ∧ ∀ᶠ k in atTop, ∀ᶠ n in atTop,
      ∀ w : a.Point k (a.q.Mark (i n) (b n) k), a.Active w →
      ∀ l r, |w.v.fixedTensor (Shield.law P) l r - a.nativeTensor w l r| ≤
        D*scale k^(-δ)/scale k

def VarianceShift : Prop :=
  ∀ (i : ℕ → Cutoff) (b : ℕ → ℝ) (x : ℝ),
    Tendsto i atTop (Cutoff.approach u) → Tendsto b atTop (𝓝 x) →
    ∃ D δ : ℝ, 0 < δ ∧ ∀ᶠ k in atTop, ∀ᶠ n in atTop,
      ∀ w : a.Point k (a.q.Mark (i n) (b n) k), a.Active w →
      a.nativeVariance w ≤ (4*Real.pi^2/Single.beta j)/scale k →
      |w.v.fixedVariance (Shield.law P) - a.nativeVariance w| ≤
        D*scale k^(-δ)/(scale k)^2

theorem shifted_of_measurements [StandardBorelSpace Ω] [Nonempty Ω]
    (hK : a.KineticShift) (hV : a.VarianceShift) :
    a.Shifted (u+Shape.correction φ) := by
  intro i b x hi hx
  obtain ⟨D,δ,hd,h⟩ := a.native_rate hi hx
  obtain ⟨C,γ,hc,h₁⟩ := hK i b x hi hx
  obtain ⟨E,ζ,he,h₂⟩ := hV i b x hi hx
  let R := max |D| (max |C| |E|)
  let η := min δ (min γ ζ)
  have hr : 0 ≤ R := (abs_nonneg _).trans (le_max_left _ _)
  refine ⟨R,η,lt_min hd (lt_min hc he),?_⟩
  filter_upwards [h,h₁,h₂,a.native_tensor,
    clock_window j (D:=D) (t:=u+Shape.correction φ) hd] with k hk h₁k h₂k hG hw
  have hn := scale_pos k
  have hb {X d : ℝ} (hX : |X| ≤ R) (hd' : η ≤ d) :
      X*scale k^(-d) ≤ R*scale k^(-η) :=
    (row_price hd' k).trans (mul_le_mul_of_nonneg_right hX (Real.rpow_nonneg hn.le _))
  have hd' := hb (X:=D) (d:=δ) (le_max_left _ _) (min_le_left _ _)
  have hc' := hb (X:=C) (d:=γ) ((le_max_left _ _).trans (le_max_right _ _))
    ((min_le_right _ _).trans (min_le_left _ _))
  have he' := hb (X:=E) (d:=ζ) ((le_max_right _ _).trans (le_max_right _ _))
    ((min_le_right _ _).trans (min_le_right _ _))
  filter_upwards [hk,h₁k,h₂k] with n hn' hg hv
  obtain ⟨w,ha,hy,ht⟩ := hn'
  have htensor := hG w ha
  have hu := (hw (G:=a.nativeTensor w) (v:=a.nativeVariance w)
    (fun l r => (htensor l r).trans (by norm_num)) hy ht).2
  refine ⟨w,htensor,hy,ht.trans hd',?_,?_⟩
  · intro l r
    rw [abs_of_nonneg hr]
    exact (hg w ha l r).trans (div_le_div_of_nonneg_right hc' hn.le)
  · rw [abs_of_nonneg hr]
    exact (hv w ha hu).trans (div_le_div_of_nonneg_right he' (sq_nonneg _))

end Trajectory.Chart.WaveRow

namespace Shape
open Trajectory.Chart

theorem InteriorClocks.of_measurements [StandardBorelSpace Ω] [Nonempty Ω]
    (hK : ∀ j u (a : WaveRow φ W j u), a.KineticShift)
    (hV : ∀ j u (a : WaveRow φ W j u), a.VarianceShift) :
    InteriorClocks φ W := by
  apply InteriorClocks.of_shift
  intro t
  filter_upwards [wave_rows φ W] with j hj
  obtain ⟨a⟩ := hj (t-correction φ)
  have h := a.shifted_of_measurements (hK _ _ a) (hV _ _ a)
  rw [sub_add_cancel] at h
  exact ⟨a,h⟩

end Shape
end Critical
