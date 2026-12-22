import Critical.ClockDiagonalMean

/-! Regularity also holds at the end of a strip, with the physical length clamped at A. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance diagonalStripFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

open Trajectory (NearLip LocalRay direction)
open Trajectory.Chart (fieldCost sensitivity)
local notation "Input" => ℝ × State × State
variable {F : ℕ → ℝ × State × State → ℝ}
local notation "kept" => Kept W φ m B J R (-β*L) p x


namespace Gauge

open TwoLoop.Physical TwoLoop.Return
variable {tail : TailRange}


variable {g : Gauge W φ m B A} {w u' : Input}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


private def adjusted (A : ℝ) (u : Input) : Input := (-max A (-u.1),u.2)

private theorem adjusted_dist (A : ℝ) (u v : Input) :
    dist (adjusted A u) (adjusted A v) ≤ dist u v := by
  rw [adjusted,adjusted,Prod.dist_eq,Prod.dist_eq]
  refine max_le_max ?_ le_rfl
  simp only [Real.dist_eq]
  by_cases hu : A ≤ -u.1
  · rw [max_eq_right hu,neg_neg]
    by_cases hv : A ≤ -v.1
    · rw [max_eq_right hv,neg_neg]
    rw [max_eq_left (le_of_not_ge hv),abs_le]
    constructor <;> linarith only [hu,hv,le_abs_self (u.1-v.1),neg_le_abs (u.1-v.1)]
  rw [max_eq_left (le_of_not_ge hu)]
  by_cases hv : A ≤ -v.1
  · rw [max_eq_right hv,neg_neg,abs_le]
    constructor <;> linarith only [hu,hv,le_abs_self (u.1-v.1),neg_le_abs (u.1-v.1)]
  rw [max_eq_left (le_of_not_ge hv),sub_self,abs_zero]
  exact abs_nonneg _

private theorem adjusted_same (g : Gauge W φ m B A) (u : Input) (y : ℝ) :
    g.scanField (-(adjusted A u).1) (adjusted A u).2.1 y =
      g.scanField (-u.1) u.2.1 y := by
  have he {t : ℝ} (ht : A ≤ t) (eq : t = max A (-u.1)) :
      g.fixedCourse (g.pos.trans_le ht) u.2.1 = g.rolling (-u.1) u.2.1 := by
    subst t
    rfl
  have hl : A ≤ -(adjusted A u).1 := by simp [adjusted]
  rw [scanField,scanField,← g.fixed_rolling hl]
  change courseField (g.fixedCourse _ u.2.1) _ _ = _
  rw [he hl (by simp [adjusted])]

def LocalModes (g : Gauge W φ m B A) (N : ℝ) (w : Input) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∃ U ∈ 𝓝 w, ∀ u ∈ U, ∀ v ∈ U,
    |g.scanVar (-u.1) u.2.1 (-N/100) - g.scanVar (-v.1) v.2.1 (-N/100)| ≤ K*dist u v ∧
    ∀ i j, |g.movingEntry N i j u - g.movingEntry N i j v| ≤ K*dist u v

theorem local_modes (h : ∀ᶠ u in 𝓝 w, g.Room u) (ha : A ≤ -w.1)
    (p : g.Shot (-N/100)) : g.LocalModes N w := by
  have hc : Continuous (adjusted A) := by unfold adjusted;fun_prop
  have he : adjusted A w = w := by simp [adjusted,max_eq_right ha]
  have hw : ∀ᶠ u in 𝓝 w, g.Room (adjusted A u) :=
    (hc.tendsto w).eventually (by rw [he];exact h)
  obtain ⟨C,hC,hs⟩ := p.mode_change
  refine ⟨1+4*C,by positivity,_,hw,?_⟩
  intro u hu v hv
  change g.Room (adjusted A u) at hu
  change g.Room (adjusted A v) at hv
  obtain ⟨h₁,h₂⟩ := hs hu hv (by simp [adjusted]) (by simp [adjusted])
  unfold scanMean at h₁
  unfold scanVar at h₂
  rw [adjusted_same,adjusted_same] at h₁ h₂
  have hd := adjusted_dist A u v
  constructor
  · exact h₂.trans (mul_le_mul (by linarith only [hC]) hd dist_nonneg (by positivity))
  intro i j
  have hm := hu.matrix_dist hv i j
  rw [Room.data,Room.data,(values _ _ hu.inside).2.2,(values _ _ hv.inside).2.2] at hm
  let f := g.scanMean (-u.1) u.2.1 (-N/100)
  let a := g.scanMean (-v.1) v.2.1 (-N/100)
  have he (k) : |f k - a k| ≤ C*dist u v :=
    (h₁ k).trans (mul_le_mul_of_nonneg_left hd hC)
  have hh (l r : Fin 4) : |TwoLoop.Physical.diff f l r - TwoLoop.Physical.diff a l r| ≤
      2*(C*dist u v) := by
    simp only [TwoLoop.Physical.diff,← sub_div,abs_div]
    refine le_trans (div_le_self (abs_nonneg _) (Difference.unit_range.1.trans
      (le_abs_self _))) ?_
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp (he 0),abs_le.mp (he (Difference.direction l r)),
      abs_le.mp (he (-Difference.direction l r))]
  have hh' := matrix_change hh (G u.2.1) i j
  rw [Matrix.add_apply,Matrix.add_apply,add_sub_add_left_eq_sub] at hh'
  change |G u.2.1 i j - G v.2.1 i j| ≤ _ at hm
  change |(G u.2.1 + matrix f) i j - (G v.2.1 + matrix a) i j| ≤ _
  rw [Matrix.add_apply,Matrix.add_apply,add_sub_add_comm]
  exact ((abs_add_le ..).trans (add_le_add (hm.trans hd) hh')).trans_eq (by ring)

end Gauge
end Critical.Shield.Method.Vary
