import PaperAlignment.EarlierPulseInputs

/-! A common local ball controls all the actual mask differences, uniformly down to the initial layer. -/

noncomputable section
namespace Critical.Shield
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open scoped FixedMass ContinuousMap InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 730000
set_option Elab.async false

namespace Method
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) (i : Cutoff)
  {β N τ n : ℝ} {s : Setup β}
  (m : Method s) (r : Mesh s N τ)
  (B c : ℝ) (d : Kinetic) (a : RealAxis.HeatSymbol) (hn : 0 < n) (j : ℕ)

private theorem earlier_coincide {k : ℕ} (hk : k ≤ j) (u : Space Ω) :
    ((m.replay r a j n).paint r hn (base i B c d j)).m k (m.data W φ i r j u) =
      ((m.rule W r a n).paint r hn (original W φ i B c d)).m k u := by
  have he := m.same_start W φ i r B c d a hn j k hk u
  let v := m.data W φ i r j u
  let p := m.startAt i r B c d a hn j k
  let b := m.prior W r a hn (original W φ i B c d) k
  have hh : (m.test r a n k p).F v = (m.test r a n k b).F u := by
    change p.A v = b.A u at he
    funext y
    simp only [test,Frozen.guarded,Probes.run,he]
  rw [Rule.equation,Rule.equation]
  ext z
  change ψ ((m.test r a n k p).smooth m.d _ v z + j₀ (jitter r j n k (m.data W φ i r j u) z)) =
    ψ ((m.test r a n k b).smooth m.d _ u z + j₀ (m.input W r n k u z))
  rw [m.jitter_data W φ i r j hk,Choice.smooth,Choice.smooth]
  simp only [hh]


end Method
end Critical.Shield
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


namespace Room
open Shot VaryMatrix
open Frozen.Reference (insertion slope)
variable (h : s.Room w)

local notation "δ₀" => 10*q.setup.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
open RealAxis.HeatSymbol


open Shot.Backheat
open scoped ContinuousMap
variable {x : UnitTorus} {R M γ : ℝ} {f : UnitTorusDomain}

open Alarm.OffBall.Collar


variable {h}

theorem earlier_mask_tape (h : s.Room w) {l : ℕ} (hl : l ≤ j) (z : ℕ → Ω) :
    h.playAmount j l (m.restoredTape W φ h.data.i s.grid j z) = h.mask l z :=
  by
    have hh := m.earlier_coincide W φ h.data.i s.grid B h.data.c h.data.kinetic h.symbol
      s.rolling_good.2.1.1 j hl (restore W z)
    rw [Rule.equation,Rule.equation] at hh
    unfold playAmount Method.amount Method.restoredTape
    rw [Function.comp_apply,Rule.equation]
    exact hh

theorem PairedAmounts.earlier_inner (ha : h.PairedAmounts j M γ) (hj : j < s.grid.k)
    (hM : 0 < M) (hγ : 0 < γ) {z z' : ℕ → Ω}
    (hx : matchOn j (m.restoredTape W φ h.data.i s.grid j z)
      (m.restoredTape W φ h.data.i s.grid j z') x R)
    {t : ℝ} (ht : t ∈ s.grid.arc j) (hr : 8*Real.exp t ≤ R)
    {u : UnitTorus} (hu : dist x u ≤ R/240)
    (l : ℕ) (hl : l < j) (y : UnitTorus)
    (hy : dist y u ≤ R/10+Real.sqrt (s.grid.t (l+1))) :
    |h.mask l z y-h.mask l z' y| ≤ M*Real.exp (-(γ/2*(R/Real.exp t))) := by
  have ht' := (s.grid.onArc hj.le ht).before
  change s.grid.t j ≤ time (-t) at ht'
  rw [time,neg_neg] at ht'
  have hv := Real.exp_pos t
  have hr' : 0 < R := by linarith only [hr,hv]
  have hw : Real.sqrt (s.grid.t (l+1)) ≤ Real.exp t :=
    Real.sqrt_le_iff.mpr ⟨hv.le,(s.grid.increasing hl hj.le).trans ht'⟩
  have hxy : dist y x ≤ R/2 := by linarith only [dist_triangle y u x,hy,hu,dist_comm u x,hr,hw,hr']
  have hh := ha l hl.le (by positivity : 0 ≤ R/2) (hx.shrink (y:=y) (by linarith only [hxy]))
  change |h.playAmount j l (m.restoredTape W φ h.data.i s.grid j z) y-
    h.playAmount j l (m.restoredTape W φ h.data.i s.grid j z') y| ≤
    M*Real.exp (-(γ*(R/2/Real.sqrt (s.grid.t (l+1))))) at hh
  rw [h.earlier_mask_tape hl.le,h.earlier_mask_tape hl.le] at hh
  refine hh.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_)) hM.le)
  rw [show γ/2*(R/Real.exp t) = γ*(R/2/Real.exp t) by ring]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity)
    (Real.sqrt_pos.mpr (s.grid.pos _)) hw) hγ.le

end Room
end Gauge
end Critical.Shield.Method.Vary