import Critical.SpatialFourthOccupation
import Critical.SpatialFourthBoth

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialFourthTransferInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 181000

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

set_option Elab.async false
variable {k n : ℕ} {D₁ ρ σ : ℝ} {F : ℕ → C(UnitTorus,ℝ)}

private def patch_limit {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (R C : ℝ)
    (Q : C(UnitTorus,ℝ)) : Prop :=
  let p := (Seed.cover (Real.sqrt_pos.mpr ha)).some
  let t := (Seed.cover (Real.sqrt_pos.mpr hb)).some
  ∀ u, ((p.litNear (fun i => ∃ y, p.label y = i ∧ Q y ≠ 0) (t.center u)
    (R*Real.sqrt a)).card:ℝ) ≤ C

private theorem matching {a b a' b' : ℝ} {ha : 0 < a} {hb : 0 < b}
    {ha' : 0 < a'} {hb' : 0 < b'} {Q Q' : C(UnitTorus,ℝ)}
    (h₁ : a = a') (h₂ : b = b') (h₃ : Q = Q') :
    patch_limit ha hb R C Q → patch_limit ha' hb' R C Q' := by
  subst a' b' Q'
  exact id

theorem covered_prefix (r : Mesh q.setup M σ) (hr : k ≤ r.k)
    (hf : GoodLayout r F k n D₁ C)
    (he : ∀ l ≤ k, r.t l = s.grid.t l) (hz : ∀ l < k, F l = h.frozenMask l z)
    (hk : k ≤ s.grid.k) (hD : 0 < D₁) (hc : 0 ≤ C) (hρ : 0 ≤ ρ)
    (hp : 16*Real.sqrt C*(m.C*(⌊A⌋₊:ℝ)+5)^2 ≤ D₁^2*ρ)
    (hw : ∀ l < k, D₁*Real.sqrt (s.grid.t (l+1)) ≤ 1/2)
    (hl : (↑(n+1+1:ℕ):ℝ)*rangeFactor s ≤ D₁^2+1) :
    h.ActivePrefix z k (n+1) (D₁^2) ρ := by
  constructor
  · intro j hj x
    obtain ⟨t,htt,ht⟩ := hf.1 j hj.le (hj.trans_le hr) x
    refine ⟨Insert.insert j t,(Finset.card_insert_le _ _).trans (Nat.succ_le_succ htt),?_⟩
    intro l hj' ha y hy hu
    rcases hj'.eq_or_lt with hh|hh
    · exact Finset.mem_insert.mpr (.inl hh)
    refine Finset.mem_insert_of_mem (ht l hh ?_ y ?_ ?_)
    · rw [he _ hj,he _ (hh.trans hj),pow_mul]; exact ha
    · rw [he _ hj]
      exact hy.trans (mul_le_mul_of_nonneg_right hl (Real.sqrt_nonneg _))
    · rw [hz _ (hh.trans hj)]
      exact hu
  · have hh : ThinPrefix s.grid (fun l => h.frozenMask l z) k (D₁+2) C := by
      intro j hj
      exact matching (ha:=r.pos (j+1)) (hb:=r.pos (j+1+1))
        (ha':=s.grid.pos (j+1)) (hb':=s.grid.pos (j+1+1)) (R:=D₁+2) (C:=C)
        (he _ hj.le) (he _ hj) (hz _ (Nat.lt_of_succ_lt hj)) (hf.2 j hj)
    intro j hj i hi
    exact occupied_prefix (s:=s) (k:=k) (j:=j) (i:=i) (D₁:=D₁) (C:=C)
      (F:= fun l => h.frozenMask l z) hk hh hD hc hρ hp (hw i (hi.trans hj)) hj hi

end Room
end Gauge
end Critical.Shield.Method.Vary
