import PaperAlignment.ShapeSweepPlace
import Critical.StripBalance

/-! Compactness along the actual determinant-adjusted clock. -/
noncomputable section
namespace Critical.Shape
open PAM4D FixedMass MeasureTheory Filter Topology Set VaryEndpoint Modes
open scoped FixedMass
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 630000


namespace Sweep
open Trajectory
local instance sweepAreaFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ ψ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {L : ℝ} (hL : 0 < L)

variable (base : Frame) {x z : Place} {C e b s : ℝ} {K : Set Place}

theorem native_clock (hz : z.2.Inside L) :
    clock ((physical hL base).f z).i ((physical hL base).f z).G = z.2.clock := by
  rw [frame_eq hL base hz,VaryEndpoint.clock,Cutoff.y]
  change 2*Real.pi^2*(Body.cut z.2 hL hz).length / (z.2.2.1*Real.sqrt L)^2 *
    Real.sqrt z.2.G.det = _
  rw [Body.length,mul_pow,Real.sq_sqrt hL.le,mul_div_mul_right _ _ hL.ne']
  rfl

theorem travel_iff (hx : x.2.Inside L) (hz : z.2.Inside L) :
    (physical hL base).move C x z s ↔
      |z.2.clock-x.2.clock| ≤ C*s ∧ ∀ i j, |z.2.G i j-x.2.G i j| ≤ C/L*s := by
  rw [Experiment.move,native_clock hL base hx,native_clock hL base hz,stationary hL base hx,
    frame_eq hL base hx,frame_eq hL base hz]
  exact and_iff_right rfl

def area (K : Set Place) (x : Place) (C e b : ℝ) : Set Place :=
  {z | z ∈ K ∧ x.1 ≤ z.1 ∧ z.1 ≤ b ∧ (physical hL base).move C x z (z.1-x.1) ∧
    Paper.BL.ld ((physical hL base).law φ ψ W x) ((physical hL base).law φ ψ W z) ≤ 3*e}

theorem compact_area (hK : IsCompact K) (hk : K ⊆ domain L) (hx : x ∈ K) :
    IsCompact (area φ ψ W hL base K x C e b) := by
  let p := physical hL base
  apply hK.of_isClosed_subset _ (fun z hz => hz.1)
  apply isSeqClosed_iff_isClosed.mp
  intro u a hu ht
  have hh (n) : u n ∈ K := (hu n).1
  have ha := hK.isClosed.mem_of_tendsto ht (.of_forall hh)
  have he := ht.fst_nhds
  have hμ : Tendsto (fun n => p.law φ ψ W (u n)) atTop (𝓝 (p.law φ ψ W a)) :=
    (physical_continuous φ ψ W hL base _ (hk ha)).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨ht,.of_forall fun n => hk (hh n)⟩)
  have hdist : Tendsto (fun n => Paper.BL.ld (p.law φ ψ W x) (p.law φ ψ W (u n)))
      atTop (𝓝 (Paper.BL.ld (p.law φ ψ W x) (p.law φ ψ W a))) :=
    (tendsto_const_nhds (x := Paper.BL.homeo.symm (p.law φ ψ W x))).dist
      ((Paper.BL.homeo.symm.continuous.tendsto _).comp hμ)
  refine ⟨ha,ge_of_tendsto he (.of_forall fun n => (hu n).2.1),
    le_of_tendsto he (.of_forall fun n => (hu n).2.2.1),?_,
    le_of_tendsto hdist (.of_forall fun n => (hu n).2.2.2.2)⟩
  have hv (n) := (travel_iff hL base (hk hx).2 (hk (hh n)).2).mp (hu n).2.2.2.1
  apply (travel_iff hL base (hk hx).2 (hk ha).2).mpr
  have hg : 0 < a.2.2.1 := by
    have := Real.pi_pos.trans_le (hk ha).2.strength.1
    exact pos_of_mul_pos_left this (Real.sqrt_nonneg _)
  have hG : Continuous Body.G := continuous_matrix Body.continuous_G
  have hc : Tendsto (fun n => (u n).2.clock) atTop (𝓝 a.2.clock) :=
    (tendsto_const_nhds.div (ht.snd_nhds.snd_nhds.fst_nhds.pow 2)
      (sq_pos_of_pos hg).ne').mul ((hG.matrix_det.sqrt.tendsto _).comp ht.snd_nhds)
  refine ⟨le_of_tendsto_of_tendsto ((hc.sub_const _).abs) ((he.sub_const _).const_mul _)
    (.of_forall fun n => (hv n).1),?_⟩
  intro i j
  have hm := ((Body.continuous_G i j).tendsto _).comp ht.snd_nhds
  exact le_of_tendsto_of_tendsto ((hm.sub_const _).abs) ((he.sub_const _).const_mul _)
    (.of_forall fun n => (hv n).2 i j)

end Sweep
end Critical.Shape
