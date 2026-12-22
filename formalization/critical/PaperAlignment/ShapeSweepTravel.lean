import PaperAlignment.ShapeSweepSource
import PaperAlignment.ShapeSweepSegment

/-! A bound on a compact physical neighborhood of each reachable
point suffices to compare the two corrected limits. -/
noncomputable section
namespace Critical.Shape
open PAM4D FixedMass MeasureTheory Filter Topology Set VaryEndpoint Modes
open scoped FixedMass
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 630000


namespace Sweep
open Trajectory
local instance sweepTravelFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ ψ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {L : ℝ} (hL : 0 < L)

variable (base : Frame) {x z : Place} {C e b s : ℝ} {K : Set Place}

open RealAxis

variable {φ ψ W base hL}
theorem contained (hx : x ∈ domain L)
    (hg : ((physical hL base).f x).G = 1) (hbase : base.i.length ≠ L)
    {r l : ℕ} (hr : l < r) (he : 0 ≤ e) (hC : 0 ≤ C)
    (hy : (physical hL base).ready φ ψ W x C e l r z) :
    z ∈ domain L ∧ matrixCube z.2.G (C/L) ∧ |z.2.clock-x.2.clock| ≤ C ∧
      Paper.BL.ld ((physical hL base).law φ ψ W x) ((physical hL base).law φ ψ W z) ≤
        r*(3*e) := by
  obtain ⟨ht,hm,hl⟩ := hy
  have hp : (0:ℝ) < r := by exact_mod_cast (Nat.zero_le _).trans_lt hr
  have hv : (l:ℝ)/r ≤ 1 := (div_le_iff₀ hp).mpr (by rw [one_mul]; exact_mod_cast hr.le)
  have hz : z.2.Inside L := by
    by_contra hn
    have hh : ((physical hL base).f z).i.length = L := by
      rw [Cutoff.length,hm.1]
      exact stationary hL base hx.2
    have hf : (physical hL base).f z = base := dif_neg hn
    exact hbase (by rwa [hf] at hh)
  have hcx := hx.2
  obtain ⟨hd,hG⟩ := (travel_iff hL base hcx hz).mp hm
  rw [frame_eq hL base hcx] at hg
  change x.2.G = 1 at hg
  rw [hg] at hG
  refine ⟨⟨?_,hz⟩,fun i j => (hG i j).trans (mul_le_of_le_one_right (by positivity) hv),
    hd.trans (mul_le_of_le_one_right hC hv),hl.trans ?_⟩
  · change z.1 = _ at ht
    rw [ht]
    exact ⟨by positivity,hv⟩
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hr.le) (by positivity)

def runs (φ ψ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (u : ℝ) : Prop :=
  ∀ m : ℝ, ∃ (i : ℕ → Cutoff) (r : ℕ → ℕ) (e : ℕ → ℝ) (B : ℝ),
    Tendsto i atTop (Cutoff.approach u) ∧
    Tendsto (fun n => (r n:ℝ)*(3*e n)) atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, 0 < r n ∧
      ∀ base : Frame, base.i.length ≠ (i n).length →
      (physical (i n).length_pos base).advance φ ψ W (source (i n) (atMass φ W (i n) m))
        (price B) (e n) (r n)

theorem runs.comparison {u : ℝ} (h : runs φ ψ W u) :
    BoundedComparison φ ψ W u := by
  apply localComparison.bounded (X := Place)
  intro m
  obtain ⟨i,r,e,B,hi,he,ha⟩ := h m
  obtain ⟨k,hk,_⟩ := (source_interior φ W u m hi).exists
  let base : Frame := ⟨i k,1,fun a b => by simp [Matrix.one_apply,eq_comm],
    by intro a b; norm_num,hk⟩
  have ht := (Cutoff.length_tendsto.comp hi).eventually (eventually_gt_atTop base.i.length)
  obtain ⟨n,hn⟩ := eventually_atTop.mp (ha.and (ht.and (source_interior φ W u m hi)))
  let τ : ℕ → ℕ := fun j => j+n
  have hτ : Tendsto τ atTop atTop := tendsto_atTop_mono (fun j => Nat.le_add_right j n) tendsto_id
  let p := fun j => physical (i j).length_pos base
  let z := fun j => source (i j) (atMass φ W (i j) m)
  have hz (j : ℕ) := hn (τ j) (Nat.le_add_left _ _)
  have hf (j : ℕ) := entry base (hz j).2.2.1 (hz j).2.2.2
  refine ⟨p ∘ τ,z ∘ τ,r ∘ τ,e ∘ τ,price B,?_,he.comp hτ,?_⟩
  · exact (hi.comp hτ).congr (fun j => (hf j).2.1.symm)
  intro j
  exact ⟨rfl,(hf j).2.2,by simp only [Function.comp_apply,p,z]; rw [(hf j).2.1]; rfl,(hz j).1.1,
    (hz j).1.2 base (hz j).2.1.ne⟩

end Sweep
end Critical.Shape
