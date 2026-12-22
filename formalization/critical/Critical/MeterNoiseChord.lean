import Critical.MeterSlopeNoise
import Critical.MeterChord

/-! The continuous surface of secants simultaneously gives the derivative
along every prescribed pair of sequences of cutoff scales. -/
noncomputable section
namespace Critical.Shield.RollingNoise.Six
open PAM4D FixedMass MeasureTheory Set Topology Filter
open scoped FixedMass NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 420000

variable {φ : UnitTorusMollifier} {a : ℝ}


variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WhiteNoiseLaw (volume : Measure UnitTorus) P}
    {Z : Ω → Surface a} {x y : ℕ → Range a} {u : Range a}

theorem Coupled.limit (h : Coupled φ W Z) (hx : Tendsto x atTop (𝓝 u)) :
    ∀ᵐ ω ∂P, Tendsto (fun n => φ.sample W (x n) ω) atTop (𝓝 (φ.sample W u ω)) := by
  filter_upwards [ae_all_iff.mpr (fun n => h (x n) u)] with ω hw
  have ht : Tendsto (fun n => ((x n:ℝ)-u)) atTop (𝓝 0) := by
    simpa only [sub_self] using (continuous_subtype_val.continuousAt.tendsto.comp hx).sub
      (tendsto_const_nhds (x := (u:ℝ)))
  have hz : Tendsto (fun n => Z ω (x n,u)) atTop (𝓝 (Z ω (u,u))) :=
    ((Z ω).continuous.tendsto _).comp (hx.prodMk_nhds tendsto_const_nhds)
  have hc := (ht.smul hz).add (tendsto_const_nhds (x := φ.sample W u ω))
  rw [zero_smul,zero_add] at hc
  exact hc.congr (fun n => by rw [hw n,sub_add_cancel])

theorem Coupled.chord (h : Coupled φ W Z) {θ : ℕ → ℝ} {v : ℝ}
    (hc : Chord θ (fun n => (x n:ℝ)) (fun n => (y n:ℝ)) (u:ℝ) v) :
    ∀ᵐ ω ∂P, Chord θ (fun n => φ.sample W (x n) ω) (fun n => φ.sample W (y n) ω)
      (φ.sample W u ω) (v • Z ω (u,u)) := by
  have hx : Tendsto x atTop (𝓝 u) := tendsto_subtype_rng.mpr hc.fst
  have hy : Tendsto y atTop (𝓝 u) := tendsto_subtype_rng.mpr hc.snd
  filter_upwards [h.limit hx,h.limit hy,ae_all_iff.mpr (fun n => h (x n) (y n))]
    with ω h₁ h₂ hw
  refine ⟨hc.ne,h₁,h₂,?_⟩
  have hz : Tendsto (fun n => Z ω (x n,y n)) atTop (𝓝 (Z ω (u,u))) :=
    ((Z ω).continuous.tendsto _).comp (hx.prodMk_nhds hy)
  exact (hc.vel.smul hz).congr (fun n => by rw [← hw n,smul_smul,smul_eq_mul])

end Critical.Shield.RollingNoise.Six
