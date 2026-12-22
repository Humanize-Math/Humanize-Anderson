import PaperAlignment.WaveClockShift

/-! Sufficient precision of the kinetic and variance coordinates when
passing from the recorded measuring matrix to identity. -/
noncomputable section
namespace Critical.Waves
open PAM4D FixedMass MeasureTheory Readout Filter Topology
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 250000


open Modes

theorem shift_window (j : ℕ) {D δ t : ℝ} (hd : 0 < δ) :
    ∀ᶠ k in atTop, ∀ {G H : Four} {v b : ℝ},
      matrixCube H (1/64) → 1 ≤ centerClock H b →
      |clock (centerClock H b)-2*Single.beta j*scale k-t| ≤ D*scale k^(-δ) →
      (∀ i l, |G i l-H i l| ≤ |D| * scale k^(-δ)/scale k) →
      |v-b| ≤ |D| * scale k^(-δ)/(scale k)^2 →
      matrixCube G (1/32) ∧ 1 ≤ centerClock G v ∧
        |clock (centerClock G v)-2*Single.beta j*scale k-t| ≤
          (shiftPrice D+D)*scale k^(-δ) := by
  have ht := ((tendsto_rpow_neg_atTop hd).comp scale_tendsto).const_mul |D|
  rw [mul_zero] at ht
  let A := 4*Real.pi^2/Single.beta j
  filter_upwards [clock_window j (D:=D) (t:=t) hd,
    ht.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/100)),
    scale_tendsto.eventually (eventually_ge_atTop (2*A))] with k hw hm hN
  intro G H v b hH hy hc hg hv
  have hn := scale_pos k
  obtain ⟨hl,hu⟩ := hw (G := H) (fun i l => (hH i l).trans (by norm_num)) hy hc
  have hb : b ≤ 1/2 := hu.trans ((div_le_iff₀ hn).mpr (show A ≤ 1/2*scale k by linarith))
  have hs : 1 ≤ scale k := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
  change |D| * scale k^(-δ) ≤ 1/100 at hm
  obtain ⟨ha,hb',he⟩ := shift_read (d := |D| * scale k^(-δ)) hs (by positivity) hm hH hl hb hg hv
  refine ⟨ha,hb',?_⟩
  have hv' := abs_add_le (clock (centerClock G v)-clock (centerClock H b))
    (clock (centerClock H b)-2*Single.beta j*scale k-t)
  rw [show clock (centerClock G v)-clock (centerClock H b) +
         (clock (centerClock H b)-2*Single.beta j*scale k-t) =
         clock (centerClock G v)-2*Single.beta j*scale k-t by ring] at hv'
  refine hv'.trans ((add_le_add he hc).trans_eq ?_)
  unfold shiftPrice
  ring

end Critical.Waves
