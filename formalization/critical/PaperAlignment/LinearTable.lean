import PaperAlignment.LinearSegment
import PaperAlignment.LinearChange

/-! The table can stop at any admissible observation. The matrix at which
the derivative is read is independent of the anchor used for the flow. -/
noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Coordinates Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace
set_option maxHeartbeats 650000
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {N K W δ D ξ ε C : ℝ} {a m L J : Kinetic} {b : Table Ω} {w y : Fast}
  {X Y : ℝ → Grid 4 → Ω → ℝ} {v : ℝ}

def segmentAt (a m : Kinetic) (s : ℝ) := m + (1-s) • (a-m)

namespace Table
def velocities (b : Table Ω) (a m : Kinetic) (s : ℝ) :=
  tangentEntry (b.d b.n) (b.t b.n) a (b.P b.n) (segmentAt a m s)

def fields (b : Table Ω) (a m : Kinetic) (s : ℝ) :=
  ordinary (b.d b.n) (b.t b.n) (segmentAt a m s)

def response (b : Table Ω) (μ : Measure Ω) (N : ℝ) (a m : Kinetic) :=
  N • tangent (reading μ N (b.t b.n) (b.d b.n) m)
    (measuredShift μ N (b.t b.n) a (b.d b.n) (b.P b.n) m)

theorem linflow (hb : Valid b a)
    (hd : Segment (b.fields a m) X (b.velocities a m) Y)
    (hm : Translated μ D N W ξ a m (b.fields a m) X (b.velocities a m) Y)
    (h : 0 < W → Nonempty (Checks b μ a L w y W K N (N^(-δ))))
    (hc : Control D C) (hN : 1 ≤ N) (hw : W = Secant.weight N v J)
    (hξ : 2*ξ+δ ≤ ε) (ha : ‖m-a‖ ≤ 2*N^(-ε))
    (hk : 0 < K) (hδ : 0 < δ)
    (hw' : 0 < W → N • tangent w y = Secant.normalize N v J) :
    ‖N⁻¹ • (b.response μ N a m).2 - J‖ + N⁻¹*|(b.response μ N a m).1-v| ≤
      2*(2*price C D + 3*K + loss K)*N^(-δ)*(‖J‖ + |v|/N) := by
  have hn := zero_lt_one.trans_le hN
  have hw₀ : 0 ≤ W := by rw [hw,Secant.weight]; positivity
  have he := hm.change hn hd
  simp only [fields,velocities,segmentAt,sub_zero,one_smul,sub_self,zero_smul,add_zero,
    show m + (a-m) = a by abel] at he
  have ht : AtAnchor (b.response μ N a a) (Secant.normalize N v J) W K N (N^(-δ)) := by
    rcases hw₀.eq_or_lt with hz | hz
    · simpa only [one_smul] using (degenerate (K := K) (ε := N^(-δ)) (r := 1)
        he hn (hw.trans (one_mul _).symm) hz.symm)
    exact ((h hz).some.linearized hb hn hz).some.anchor hn hw₀ (hw' hz)
  have he' : ‖b.response μ N a m - Secant.normalize N v J‖ ≤
      (2*price C D + 3*K + loss K)*N^(-δ)*W :=
    he.linear hc hN hw₀ hξ ha hk hδ ht
  simp only [Secant.normalize,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs] at he'
  have hu : N⁻¹ • (b.response μ N a m).2 - J = N⁻¹ • ((b.response μ N a m).2 - N • J) := by
    rw [smul_sub,inv_smul_smul₀ hn.ne']
  rw [hu,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),← mul_add]
  exact (mul_le_mul_of_nonneg_left (add_le_add (max_le_iff.mp he').2
    (max_le_iff.mp he').1) (inv_pos.mpr hn).le).trans_eq (by
      rw [hw,Secant.weight]
      field_simp
      ring)

end Table
end Critical.LinearFlow.Meter
