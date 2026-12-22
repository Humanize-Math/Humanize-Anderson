import PaperAlignment.ShapeSweepTravel
import Critical.StripStateBox

/-! Compact neighborhoods for the shape sweep at a single cutoff. -/
noncomputable section
namespace Critical.Shape
open PAM4D FixedMass MeasureTheory Filter Topology Set VaryEndpoint Modes
open scoped FixedMass
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 630000


namespace Sweep
open Trajectory
local instance sweepBoxFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ ψ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {L : ℝ} {hL : 0 < L}

variable {base : Frame} {x z : Place} {C e b s : ℝ} {K : Set Place}

open RealAxis Shield Shield.Method Shield.Method.Vary
variable {β N B D : ℝ} {q : Seed.Plan β} {m : Method q.setup}
local notation "Input" => ℝ × Body × Body
local notation "Coord" => Set.Icc (0:ℝ) 1

variable {w : Place} {ν : Law} {Y δ : ℝ}
open Metric

theorem compact_domain (h : 1 ≤ L) : IsCompact (domain L) := by
  let V := Icc (0:ℝ) 1 ×ˢ closedBall (0:Body) (stateSize ⌊L⌋₊)
  have hc : IsCompact V := isCompact_Icc.prod (isCompact_closedBall _ _)
  apply hc.of_isClosed_subset _ (fun z hz => ⟨hz.1,hz.2.size h (Nat.lt_floor_add_one L).le⟩)
  apply isSeqClosed_iff_isClosed.mp
  intro u a hu ht
  have hh := ht.snd_nhds
  exact ⟨isClosed_Icc.mem_of_tendsto ht.fst_nhds (.of_forall fun n => (hu n).1),
    isClosed_Icc.mem_of_tendsto (hh.snd_nhds.fst_nhds.mul_const _)
      (.of_forall fun n => (hu n).2.strength),
    le_of_tendsto hh.fst_nhds.abs (.of_forall fun n => (hu n).2.mass),
    le_of_tendsto ((Body.kinetic.continuous.tendsto _).comp hh).norm
      (.of_forall fun n => (hu n).2.matrix)⟩

theorem clock_at (hw : w ∈ domain L) :
    ContinuousAt (fun z : Place => z.2.clock) w := by
  have hg : 0 < w.2.2.1 :=
    pos_of_mul_pos_left (Real.pi_pos.trans_le hw.2.strength.1) (Real.sqrt_nonneg _)
  have hG : Continuous Body.G := continuous_matrix Body.continuous_G
  exact (continuousAt_const.div (continuous_snd.snd.fst.continuousAt.pow 2)
    (sq_pos_of_pos hg).ne').mul ((hG.matrix_det.sqrt.comp continuous_snd).continuousAt)

def box (φ ψ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (hL : 0 < L) (base : Frame) (C Y δ : ℝ) (ν : Law) : Set Place :=
  {z | z ∈ domain L ∧ matrixCube z.2.G ((C+1)/L) ∧ |z.2.clock-Y| ≤ C+1 ∧
    Paper.BL.ld ν ((physical hL base).law φ ψ W z) ≤ δ}

theorem compact_box (h : 1 ≤ L) : IsCompact (box φ ψ W hL base C Y δ ν) := by
  apply (compact_domain h).of_isClosed_subset _ (fun z hz => hz.1)
  apply isSeqClosed_iff_isClosed.mp
  intro u a hu ht
  have hh (n) := (hu n).1
  have ha := (compact_domain h).isClosed.mem_of_tendsto ht (.of_forall hh)
  have hμ := (physical_continuous φ ψ W hL base _ ha).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨ht,.of_forall hh⟩)
  have hd := (tendsto_const_nhds (x := Paper.BL.homeo.symm ν)).dist
    ((Paper.BL.homeo.symm.continuous.tendsto _).comp hμ)
  refine ⟨ha,?_,le_of_tendsto ((((clock_at ha).tendsto.comp ht).sub_const Y).abs)
    (.of_forall fun n => (hu n).2.2.1),le_of_tendsto hd (.of_forall fun n => (hu n).2.2.2)⟩
  intro i j
  have hm := ((Body.continuous_G i j).tendsto _).comp ht.snd_nhds
  exact le_of_tendsto ((hm.sub_const _).abs) (.of_forall fun n => (hu n).2.1 i j)

theorem box_near (hw : w ∈ domain L)
    (hroom : ∀ᶠ z : Place in 𝓝 w, z.2.Inside L)
    (hg : matrixCube w.2.G (C/L)) (hy : |w.2.clock-Y| ≤ C)
    (hd : Paper.BL.ld ν ((physical hL base).law φ ψ W w) < δ) :
    box φ ψ W hL base C Y δ ν ∈ 𝓝[{z : Place | z.1 ∈ Icc (0:ℝ) 1}] w := by
  have hm : ∀ᶠ z : Place in 𝓝 w, matrixCube z.2.G ((C+1)/L) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    have ht := ((Body.continuous_G i j).comp continuous_snd).continuousAt (x := w)
    exact ((ht.tendsto.sub_const _).abs).eventually (ge_mem_nhds
      ((hg i j).trans_lt (div_lt_div_of_pos_right (lt_add_one C) hL)))
  have ht := (((clock_at hw).tendsto.sub_const Y).abs).eventually
    (ge_mem_nhds (hy.trans_lt (lt_add_one C)))
  have hν := (physical_continuous φ ψ W hL base _ hw).tendsto
  have hb := ((tendsto_const_nhds (x := Paper.BL.homeo.symm ν)).dist
    ((Paper.BL.homeo.symm.continuous.tendsto _).comp hν)).eventually (ge_mem_nhds hd)
  obtain ⟨U,hU,h'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hb
  refine mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr ⟨_,(hroom.and (hm.and ht)).and hU,?_⟩
  rintro z ⟨⟨⟨hr,hg',hy'⟩,hu⟩,hz⟩
  exact ⟨⟨hz,hr⟩,hg',hy',h' ⟨hu,hz,hr⟩⟩

end Sweep
end Critical.Shape
