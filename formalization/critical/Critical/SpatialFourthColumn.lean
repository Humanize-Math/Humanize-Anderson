import Critical.SpatialFourthInsert

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialFourthColumnInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 340000
set_option Elab.async false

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
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2


open Shot.Backheat
open scoped ContinuousMap
variable {x : UnitTorus} {R : ℝ} {f : UnitTorusDomain}


open Spatial.Gate
variable {i : ℕ} {u : UnitTorusL2} {C T D₀ M : ℝ} {z : ℕ → Ω}
local notation "μ" => (volume : Measure UnitTorus)
local notation "σ₀" => s.grid.t (i+1)
local notation "r₀" => Real.sqrt (σ₀)
local notation "r₁" => Real.sqrt τ
local notation "range₀" => m.C*(⌊A⌋₊:ℝ)*(r₁)

variable {ε r : ℝ} {hj : j < s.grid.k}


def entryBound (s : Gauge W φ m B A) (j : ℕ) (u : UnitTorusL2) (r : ℝ) :=
  (2+4*(‖u‖^2 * s.grid.t (j+1)/(10*q.setup.δ) + 1))*r/(10*q.setup.δ)

def selected (h : s.Room w) (hj : j < s.grid.k) (z : ℕ → Ω) :=
  Frozen.Reference.green h hj z h.frozen_above

structure ColumnCharge (h : s.Room w) (hj : j < s.grid.k) (z : ℕ → Ω)
    (x : UnitTorus) (l : Fin (m.probes (r₁)).m) (M C ε r : ℝ) : Prop where
  ne : 0 ≤ ε
  hr : 0 < r
  small : r ≤ 1
  margin : ε*τ < r^2
  ritz : Local.Ritz (decisionMatrix) (h.frozenLayer j z) τ ε (testing (range₀) x)
    Set.univ ((m.probes (r₁)).p l x)
  localize : Spatial.Fourth.Charge
    (h.selected hj z ((m.probes (r₁)).p l x)) s.startTime τ M C τ

private theorem align (a b c d r : ℝ) :
    a + c*d*r/b = a + c*(d*r/b) := by ring

variable {h} {l : Fin (m.probes (Real.sqrt (s.grid.t (j+1)))).m}
theorem ColumnCharge.compressed (c : h.ColumnCharge hj z x l M C ε r) (D : Op) :
    let f := h.selected hj z ((m.probes (r₁)).p l x)
    |h.frozenVectorRate j z 0 D x l| ≤ ‖⟪D f,f⟫_ℂ‖/τ +
      ‖D‖*entryBound s j ((m.probes (r₁)).p l x) r := by
  intro f
  let p := (m.probes (r₁)).p l x
  have he := Frozen.Reference.frozen_bounded_direction h hj z h.frozen_above D p
    c.ne c.hr c.small c.margin c.ritz
  exact he.trans_eq (align _ _ _ _ _)


theorem ColumnCharge.insert (c : h.ColumnCharge hj z x l M C ε r)
    (hp : RateProbes s K) (hn : (⌊A⌋₊:ℝ) ≤ M) (h₁ : 1 ≤ (⌊A⌋₊:ℝ))
    (hi : i < j) (Q : C(UnitTorus,ℝ)) :
    |h.frozenVectorRate j z 0 (s.update i Q) x l| ≤
      priceAt s i * ((C^2 * Real.sqrt ((μ).real (Spatial.Gate.occupied x (range₀) (r₀) Q)))*
        Spatial.Gate.mass x (range₀) (r₀) Q)/τ +
      priceAt s i * ‖Q‖ * entryBound s j ((m.probes (r₁)).p l x) r := by
  have ht := s.grid.pos (j+1)
  have hn' := s.rolling_good.2.1.1
  have hσ := s.grid.pos (i+1)
  have he : σ₀/(⌊A⌋₊:ℝ)^2 ≤ 1 := (div_le_self hσ.le
    (one_le_pow₀ h₁)).trans (s.grid.unit _ (hi.trans hj))
  have hs := c.localize.smooth hσ hn' he hn (s.grid.first _ (hi.trans hj))
    (s.grid.increasing (Nat.succ_le_succ hi.le) hj)
  have hh := cut_inner (s:=s) (i:=i) Q x (range₀) hs
  rw [h.cut_effect (i:=i) hj hp]
  refine (c.compressed _).trans (add_le_add (div_le_div_of_nonneg_right hh ht.le) ?_)
  have hd := q.setup.pos
  have hr := c.hr
  exact mul_le_mul_of_nonneg_right (update_norm _ _ _ (norm_nonneg Q)
    (fun y => (cut_size x _ _ Q y).trans (by simpa only [Real.norm_eq_abs] using Q.norm_coe_le_norm y)))
    (by unfold entryBound; positivity)

end Room
end Gauge
end Critical.Shield.Method.Vary
