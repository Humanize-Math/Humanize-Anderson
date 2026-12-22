import PaperAlignment.CommonPhiTable

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open TwoLoop.Return.Difference
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 120000
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {N A C θ g H J a b : ℝ} {j : ℕ}
local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "rad" => Tangent.Radii.radius N A θ

namespace PhiTable
variable (d : PhiTable μ N A θ) {X : Bloc}
local notation "load₀" => d.physicalReadings

def meanBill (X : Bloc) (i : ℕ) :=
  |(load₀).m i X|+‖(load₀).z i X‖+(load₀).F i X

def validThird (X : Bloc) (i : ℕ) :=
  Cubic.Price (rad i ^ 2) ((load₀).U i X) (Cubic.third μ (d.slots X i))

def validMean (X : Bloc) (i : ℕ) :=
  Fourth.Thermal.Estimate (Fourth.Thermal.cut i (rad i ^ 2)) (d.meanField i X) (rad i ^ 2 * (load₀).F i X)

include d in
theorem thermal_step (h : Regime C N θ) (hj : j < endIndex) :
    Fourth.Thermal.cut j (rad j ^ 2) ≤ rad (j+1) ^ 2 := by
  have hp := d.fit.pos hj.le
  have hl := (le_div_iff₀ hp).mp (h.bounds d.fit hj).1
  exact (Fourth.Thermal.cut_bounds j (sq_nonneg _)).2.trans
    (pow_le_pow_left₀ hp.le (by linarith only [hp,hl]) 2)

/-- Exact fourth-order rescaling. The increment is paid at the large end
of the annulus. Both projections use physical frequencies and consequently
commute with taking the difference of the two tangent means. -/
theorem reading_forward {L : ℝ} (h : Regime C N θ) {g H : ℝ} (hg : 0 < g) (hq : g^2*N ≤ 64)
    (hc : 1 ≤ C) (X : Bloc) (hj : j < endIndex)
    (hold : Fourth.Thermal.Estimate (Fourth.Thermal.cut j (rad j ^ 2)) (d.meanField j X) L)
    (h₁ : Fourth.Thermal.Estimate (rad (j+1)^2) (d.meanField (j+1) X - d.meanField j X)
      (rad (j+1) ^ 2*(N^(1/5000:ℝ)*g*H))) :
    let b := (h.geometry d.fit hg hq).budget h.ready
    d.physicalReadings.F (j+1) X ≤ b.C*b.d j*d.physicalReadings.F j X + b.a*b.g*H := by
  intro b
  rw [d.reading_fourth,d.reading_fourth,Fourth.Thermal.cut_succ]
  have hs := sq_pos_of_pos (d.fit.pos hj.le)
  have ht := hold.transport hs (sq_pos_of_pos (d.fit.pos hj)) (d.thermal_step h hj) h₁
  rw [← div_pow,← inv_div,inv_pow] at ht
  exact ht.trans (add_le_add (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (inv_nonneg.mpr (sq_nonneg _)) hc)
    (Fourth.Thermal.limit_nonnegative _ hs.le _)) le_rfl)

def difference (X : Bloc) (j : ℕ) := d.meanField (j+1) X - d.meanField j X

/-- All three norms apply to one increment of the physical multiplier.
In particular, no inverse heat evolution acts on a differentiated norm. -/
structure MeanPass (X : Bloc) (j : ℕ) (g H : ℝ) : Prop where
  scalar : rad j ^ 2 * |d.difference X j 0| ≤ N^(1/5000:ℝ)*g*H
  projected : ‖Tangent.Match.project (d.difference X j)‖ ≤ N^(1/5000:ℝ)*g*H
  fourth : Fourth.Thermal.Estimate (rad (j+1)^2) (d.difference X j) (rad (j+1)^2 * (N^(1/5000:ℝ)*g*H))

variable {d}

theorem MeanPass.propagate (h : d.MeanPass X j g H) (hj : j < endIndex)
    (hr : Regime C N θ) (hg : 0 < g) (hq : g^2*N ≤ 64)
    (hc : 1 ≤ C) (hp : d.validMean X j) :
    let b := (hr.geometry d.fit hg hq).budget hr.ready
    let T := d.physicalReadings
    d.validMean X (j+1) ∧ |T.m j X - b.d j*T.m (j+1) X| ≤ b.a*b.g*H ∧
    ‖T.z j X - T.z (j+1) X‖ ≤ b.a*b.g*H ∧
    T.F (j+1) X ≤ b.C*b.d j*T.F j X + b.a*b.g*H := by
  intro b T
  have ht := d.fit.pos hj
  have hs := d.fit.pos hj.le
  unfold validMean at hp
  refine ⟨?_,?_,?_,d.reading_forward hr hg hq hc X hj hp h.fourth⟩
  · have hx := (hp.later (d.thermal_step hr hj)).add h.fourth
    rw [difference,add_sub_cancel] at hx
    unfold validMean
    rw [d.reading_fourth,Fourth.Thermal.cut_succ,Fourth.Thermal.limit,mul_div_cancel₀ _ (sq_pos_of_pos ht).ne']
    exact hx.sharp
  · unfold T
    rw [d.reading_mass j hj.le,d.reading_mass (j+1) hj]
    change |rad j ^ 2 * d.meanField j X 0 - ((rad (j+1) / rad j)^2)⁻¹ *
      (rad (j+1) ^ 2 * d.meanField (j+1) X 0)| ≤ N^(1/5000:ℝ)*g*H
    have hu := h.scalar
    rw [difference,Pi.sub_apply,abs_sub_comm,← abs_of_nonneg (sq_nonneg (rad j)),
      ← abs_mul,mul_sub] at hu
    rw [show ((rad (j+1) / rad j)^2)⁻¹ * (rad (j+1) ^ 2 * d.meanField (j+1) X 0) =
      rad j ^ 2 * d.meanField (j+1) X 0 by field_simp;ring]
    exact hu
  · unfold T
    rw [d.reading_matrix j hj.le,d.reading_matrix (j+1) hj,norm_sub_rev,← map_sub]
    exact h.projected

end PhiTable
end Critical.Shield.Prescribed
