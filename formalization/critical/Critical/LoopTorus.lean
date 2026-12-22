import Critical.LoopAverage
import Critical.LoopBlend

/-! A common finite part on the growing torus. It does not depend
on the period or the terminal heat time. -/
noncomputable section
namespace Critical.TwoLoop.Return
open Filter MeasureTheory Set
open scoped Topology
set_option maxHeartbeats 410000
variable {T U K D : ℝ} {f g : ℝ → ℝ}
open PAM4D FixedMass
local notation "X" => Coordinates 4
variable (m : UnitTorusMollifier) {t : ℝ}

variable {L : ℝ}

theorem torus_int (hL : 0 < L) (hx : m.radius ≤ L/2) (ht : 0 < T)
    (hu : T ≤ L^2) : IntervalIntegrable (torusWeight m L) volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le]
  have hi : IntegrableOn (fun _ => (imageCost+1)/L^2) (Ioc (0:ℝ) T) :=
    integrableOn_const.mpr (.inr (by simp))
  have hj : IntegrableOn (weight m) (Ioc (0:ℝ) T) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mp (weight_int m ht)
  refine Integrable.mono' (hi.add hj.abs) (torus_measurable m L).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t hz
  rw [Real.norm_eq_abs]
  have hh := abs_sub_le (torusWeight m L t) (weight m t) 0
  simp only [sub_zero] at hh
  exact hh.trans
    (add_le_add (torus_error m hL hx hz.1 (hz.2.trans hu)) le_rfl)

theorem profile_torus :
    ∃ B : ℝ, ∀ {L T : ℝ}, 0 < L → m.radius ≤ L/2 → 1 ≤ T → 2*T ≤ L^2 →
      |triangle (torusWeight m L) T - (Real.log T+B)| ≤
        2*((imageCost+1)/L^2)*T + 2*m.radius^2/T := by
  obtain ⟨B,hB⟩ := (physical_profile m).stability
  refine ⟨B,fun {_ _} hL hx ht hu => hB _ ht _ _ (torus_int m hL hx
    (by have := zero_lt_one.trans_le ht;positivity) hu) ?_⟩
  exact fun _ hh => torus_error m hL hx hh.1 (hh.2.trans hu)

def isotropic (m : UnitTorusMollifier) (L ℓ : ℝ) :=
  triangle (torusWeight (blend m) L) (ℓ^2) / (4*Real.pi^2)

def d₀ := 1/(2*Real.pi^2)

theorem finite_torus :
    ∃ B : ℝ, ∀ {L ℓ : ℝ}, 0 < L → 8*m.radius ≤ L → 1 ≤ ℓ → 2*ℓ^2 ≤ L^2 →
      |isotropic m L ℓ - (d₀ * Real.log ℓ+B)| ≤
        (2*((imageCost+1)/L^2)*ℓ^2 + 32*m.radius^2/ℓ^2) / (4*Real.pi^2) := by
  obtain ⟨B,hB⟩ := profile_torus (blend m)
  refine ⟨B/(4*Real.pi^2),fun {L ℓ} hL hx ht hu => ?_⟩
  have hh := hB hL (by change 4*m.radius ≤ _;linarith only [hx]) (one_le_pow₀ ht) hu
  rw [Real.log_pow,Nat.cast_ofNat,show 2*(blend m).radius^2 = 32*m.radius^2 by
    change 2*(4*m.radius)^2 = _;ring] at hh
  rw [isotropic,d₀,show 1/(2*Real.pi^2)*Real.log ℓ = 2*Real.log ℓ/(4*Real.pi^2) by ring,
    ← add_div,← sub_div,abs_div,abs_of_pos (by positivity : 0 < 4*Real.pi^2)]
  exact div_le_div_of_nonneg_right hh (by positivity)

end Critical.TwoLoop.Return
