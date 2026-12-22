import Critical.TransitCloudEarlier

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitCloudPriceInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Shot

private theorem initial_price {i D : ℕ} (hj : j < s.grid.k) (hi : i ≤ j)
    (ht : s.grid.t (j+1) ≤ A^D*s.grid.t (i+1)) :
    Shot.price s i j * s.grid.t (j+1) ≤ 2*q.setup.M*q.setup.loss.K*A^(D+1) := by
  have ha := s.pos
  have hp := q.setup.nonneg
  have hi' := s.grid.pos i
  have hj' := s.grid.pos (j+1)
  have hc : s.grid.t (i+1) ≤ 2*s.grid.t i := by
    refine (s.grid.step i (hi.trans_lt hj)).2.trans (mul_le_mul_of_nonneg_right ?_ hi'.le)
    linarith only [q.setup.step,q.setup.small]
  have hw : s.grid.t (j+1) ≤ A^D*(2*s.grid.t i) :=
    ht.trans (mul_le_mul_of_nonneg_left hc (pow_nonneg ha.le _))
  have hk : 0 ≤ q.setup.loss.K*A := (Nat.cast_nonneg _).trans s.grid.count
  refine (mul_le_mul_of_nonneg_right (price_le s i j hj.le) hj'.le).trans ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_right s.grid.count (by positivity)) hw
    hj'.le (by positivity)).trans_eq ?_
  field_simp
  ring

def regularPrice (q : Plan β) (A : ℝ) (D : ℕ) := 2*q.setup.M*q.setup.loss.K*A^(D+1)

def regularSize (q : Plan β) (A : ℝ) (D : ℕ) (C : ℝ) :=
  C+(regularPrice q A D + 2 + 2*A^D)*(C/β)

def regularError (q : Plan β) (A : ℝ) (D : ℕ) (C ε : ℝ) :=
  regularPrice q A D*(leak ⌊A⌋₊*(C/β)+Real.sqrt (ε/(10*q.setup.δ)))

private theorem parts {A u t b p C E ε P Q : ℝ} (hb : 0 < b) (hu : 0 < u)
    (ht : 0 < t) (hC : 0 ≤ C) (hp : 0 ≤ p) (hE : 0 ≤ E)
    (h₁ : p*t ≤ P) (h₂ : t ≤ A*u) :
    let F := t/b*C
    let L := C+(p*F+(2/t+2/u)*F)
    let e := p*(E*F+t*Real.sqrt (ε/Q))
    0 ≤ L ∧ L ≤ C+(P+2+2*A)*(C/b) ∧
    0 ≤ e ∧ e ≤ P*(E*(C/b)+Real.sqrt (ε/Q)) := by
  dsimp only
  refine ⟨by positivity,?_,by positivity,?_⟩
  · have hh : t/u ≤ A := (div_le_iff₀ hu).mpr h₂
    have he : p*t+2+2*(t/u) ≤ P+2+2*A := by linarith only [h₁,hh]
    have eq : p*(t/b*C)+(2/t+2/u)*(t/b*C) = (p*t+2+2*(t/u))*(C/b) := by
      field_simp
      ring
    rw [eq]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right he (by positivity))
  · exact (show p*(E*(t/b*C)+t*Real.sqrt (ε/Q)) = p*t*(E*(C/b)+Real.sqrt (ε/Q))
      by ring).le.trans (mul_le_mul_of_nonneg_right h₁ (by positivity))

private theorem scalar_earlier {d t H T L E Z F M e : ℝ}
    (ht : 0 < t) (h₁ : d^2 ≤ t^2) (h₂ : 0 ≤ H) (h₃ : 0 ≤ T)
    (hL : 0 ≤ L) (hl : L ≤ M) (hE : 0 ≤ E) (he : E ≤ e) :
    (d^2 * (H * L^2 + T * (E*(2*L+E))) + Z*(t*F)^2)/t ≤
      t*(H*M^2 + T*(e*(2*M+e)) + Z*F^2) := by
  have hm := hL.trans hl
  have h₄ := hE.trans he
  have h : d^2 * (H * L^2 + T * (E*(2*L+E))) ≤ t^2 * (H*M^2 + T*(e*(2*M+e))) := by
    gcongr
  rw [div_le_iff₀ ht]
  linarith only [h]

namespace Room
variable (h : s.Room w) {i : ℕ} (hj : j < s.grid.k) (hi : i < s.grid.k)
    (z : ℕ → Ω) (v : Input) (V U : UnitTorusOperator)
local notation "c₀" => h.faceContact hj
local notation "d₀" => h.faceContact hi
local notation "t₀" => s.grid.t (j+1)
local notation "t₁" => s.grid.t (i+1)

theorem earlier_price {D : ℕ} {C : ℝ} (hC : 0 ≤ C) (ε : ℝ) (hi' : i ≤ j)
    (ht : t₀ ≤ A^D*t₁) :
    let T := sandwich (d₀) z v.2.1 U
    let L := regularSize q A D C
    let E := regularError q A D C ε
    let H := Real.sqrt (Shot.energy (div_pos (s.grid.pos (i+1))
      (by norm_num : (0:ℝ) < 16)) T)
    h.earlierBudget hj hi z v V U C ε ≤ t₀*(H*L^2 + ‖T‖*(E*(2*L+E)) +
      ‖V-U‖*(C/β)^2) := by
  intro T L E H
  have hu := s.grid.pos (i+1)
  have hv := s.grid.pos (j+1)
  have hd : (d₀).base^2 ≤ t₀^2 := by
    refine (Tariff.right (d₀)).trans ?_
    rw [h.face_time hi]
    exact pow_le_pow_left₀ hu.le (s.grid.increasing (Nat.succ_le_succ hi') hj) 2
  obtain ⟨h₁,h₂,h₃,h₄⟩ := parts (ε := ε) (Q := 10*q.setup.δ) q.beta hu hv hC
    (price_nonneg s i j) (show 0 ≤ leak ⌊A⌋₊ by unfold leak; positivity)
    (initial_price hj hi' ht) ht
  dsimp only [earlierBudget,columnSize]
  rw [h.face_time hj,h.face_time hi]
  have hg := scalar_earlier (Z := ‖V-U‖) (F := C/β) hv hd
    (show 0 ≤ H from Real.sqrt_nonneg _) (norm_nonneg T) h₁ h₂ h₃ h₄
  rw [show t₀*(C/β) = t₀/β*C by ring] at hg
  exact hg

end Room

end Gauge
end Critical.Shield.Method.Vary
