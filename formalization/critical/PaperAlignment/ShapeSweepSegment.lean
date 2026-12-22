import PaperAlignment.ShapeSweepSpeed
import PaperAlignment.ShapeSweepArea
import PaperAlignment.ShapeSweepTestTable

/-! Local uniform bounds on the selected velocity are required only
in the limit at the base state. Only the smoothed averages are varied. -/
noncomputable section
namespace Critical.Shape
open PAM4D FixedMass MeasureTheory Filter Topology Set VaryEndpoint Modes
open scoped FixedMass
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 630000


namespace Sweep
open Trajectory
local instance sweepSegmentFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ ψ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {L : ℝ} (hL : 0 < L)

variable (base : Frame) {x z : Place} {C e b s : ℝ} {K : Set Place}

open RealAxis
variable {B N : ℝ} {O : Place → (Fourier → ℝ) → ℝ}

def mobile (L B : ℝ) (w : Place) (v : Body) :=
  L * ‖v.2.2‖ ≤ B ∧ L^2*|2*w.2.2.1*v.2.1| ≤ B

theorem mobile.step {w : Place} {v : Body} (h : mobile L B w v) (hB : 0 ≤ B)
    {z : ℕ → Place} (hz : Tendsto z atTop (𝓝 w)) {d : ℕ → ℝ}
    (hd : ∀ n, 0 < d n) (hd' : Tendsto d atTop (𝓝 0)) :
    ∀ᶠ n in atTop, (z n).2.Inside L → (forward (z n) v (d n)).2.Inside L →
      matrixCube (z n).2.G (1/32) →
      (physical hL base).move (price B) (z n) (forward (z n) v (d n)) (d n) := by
  have ha : Tendsto (fun n => L^2*|2*(z n).2.2.1*v.2.1+d n*v.2.1^2|) atTop
      (𝓝 (L^2*|2*w.2.2.1*v.2.1|)) := by
    simpa only [zero_mul,add_zero] using
      ((((hz.snd_nhds.snd_nhds.fst_nhds.const_mul 2).mul_const v.2.1).add
      (hd'.mul_const (v.2.1^2))).abs.const_mul (L^2))
  have hb : Tendsto (fun n => B/L*d n) atTop (𝓝 0) := by simpa using hd'.const_mul (B/L)
  filter_upwards [ha.eventually (ge_mem_nhds (show L^2*|2*w.2.2.1*v.2.1| < B+1 by
    linarith only [h.2])), hb.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/64))]
    with n hn hm hx hy hg
  rw [travel_iff hL base hx hy]
  exact ⟨chord_clock hL hB (hd n).le h.1 hm hg hx hy hn, fun i j =>
    (matrix_change hL (hd n).le h.1 i j).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (price_ge hB) hL.le) (hd n).le)⟩

def passes (K : Set Place) (O : Place → (Fourier → ℝ) → ℝ)
    (N B e b : ℝ) (w : Place) : Prop :=
  K ∈ 𝓝[{z : Place | z.1 ∈ Icc (0:ℝ) 1}] w ∧
  ∃ v : Body, mobile L B w v ∧
    ∀ z : ℕ → Place, (∀ n, z n ∈ K) → Tendsto z atTop (𝓝 w) →
    ∀ d : ℕ → ℝ, (∀ n, 0 < d n) → Tendsto d atTop (𝓝 0) →
      ∀ f, Controlled N f → ∀ᶠ n in atTop, (z n).1+d n ≤ b →
        |O (z n) f - O (forward (z n) v (d n)) f| ≤ e*d n

variable {φ ψ W hL base}

theorem segment_of_tests (hK : IsCompact K) (hk : K ⊆ domain L)
    (hg : ∀ z ∈ K, matrixCube z.2.G (1/32))
    (hB : 0 ≤ B) (he : 0 ≤ e) (hx : x ∈ K) (hb : b ≤ 1)
    (t : TestTable K ((physical hL base).law φ ψ W) O N e)
    (hpass : ∀ w ∈ area φ ψ W hL base K x (price B) e b, passes (L := L) K O N B e b w) :
    (physical hL base).segment φ ψ W x (price B) e b := by
  let p := physical hL base
  let q : Piece Place := ⟨K,hK,p.time,p.law φ ψ W,t.observe,p.move (price B),
    p.move_self _,fun h h' => p.move_add h h',e,he,t.accurate⟩
  refine ⟨q,rfl,rfl,rfl,rfl,hx,compact_area φ ψ W hL base hK hk hx,?_⟩
  intro w hw z hz hzw d hd hd'
  obtain ⟨hnear,v,hv,hobs⟩ := hpass w hw
  let y (n : ℕ) := forward (z n) v (d n)
  have hy : Tendsto y atTop (𝓝 w) := by
    have hu := hzw.add (hd'.smul (tendsto_const_nhds (x := ((1:ℝ),v))))
    simp only [zero_smul,add_zero] at hu
    refine hu.congr fun n => ?_
    exact Prod.ext (by simp [y,forward]) rfl
  have hr : ∀ᶠ n in atTop, (z n).1+d n ≤ b → y n ∈ K := by
    obtain ⟨U,hU,hUK⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hnear
    filter_upwards [hy.eventually hU] with n hn hl
    exact hUK ⟨hn,add_nonneg (hk (hz n).1).1.1 (hd n).le,hl.trans hb⟩
  letI := t.finite
  have hall := eventually_all.mpr fun i => hobs z (fun n => (hz n).1) hzw d hd hd' _
    (t.smooth i)
  filter_upwards [hr,hv.step hL base hB hzw hd hd',hall] with n hn hmove hob hl
  have hs := hn hl
  exact ⟨y n,hs,rfl,hmove (hk (hz n).1).2 (hk hs).2 (hg _ (hz n).1),fun f hf => by
    change |t.observe (z n) f-t.observe (y n) f| ≤ e*d n
    rw [TestTable.observe,TestTable.observe,dif_pos hf,dif_pos hf]
    exact hob _ hl⟩

end Sweep
end Critical.Shape
