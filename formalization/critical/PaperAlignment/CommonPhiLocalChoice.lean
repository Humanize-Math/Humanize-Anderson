import PaperAlignment.CommonPhiQuietMask

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiLocalChoiceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

open Tangent Alarm
open Gauge.Shot (channel channel_norm channel_apply)
namespace PhiPlane
local notation "unitμ" => (volume : Measure UnitTorus)

namespace LocalSeed

variable {a : RealAxis.HeatSymbol} {A : Hamiltonian} {t δ : ℝ} {S : Set UnitTorus}

def CoerciveOn (a : RealAxis.HeatSymbol) (A : Hamiltonian) (t δ : ℝ) (S : Set UnitTorus) :=
  ∀ u, Screen.Supported u S → δ/t * Screen.mass u ≤ Screen.level a (Screen.form A) t u

theorem CoerciveOn.rayleigh {R : ℝ} {y : UnitTorus} (ht : 0 < t) (hR : 0 < R)
    (hA : CoerciveOn a A t δ (testing R y)) :
    δ ≤ Screen.rayleigh a (Screen.form A) t (testing R y) := by
  obtain ⟨u,hu,hm⟩ := Alarm.supported_positive y hR
  refine le_csInf ⟨_,u,hu,hm,rfl⟩ ?_
  rintro _ ⟨v,hv,hv',rfl⟩
  rw [le_div_iff₀ hv',mul_comm t]
  have he := hA v hv
  rwa [div_mul_eq_mul_div,div_le_iff₀ ht] at he

theorem CoerciveOn.reading (ht : 0 < t) (hd : 0 < δ)
    (hg : CoerciveOn a A t δ S) (p : UnitTorusL2) :
    Local.reading a A t S p ≤ ‖p‖^2/δ := by
  refine (div_le_iff₀ ht).mpr ?_
  rw [div_mul_eq_mul_div]
  refine csSup_le ⟨0,Local.zero a A t S p⟩ ?_
  rintro z ⟨u,hu,rfl⟩
  have hh := hg u hu
  unfold Screen.mass at hh
  have hi := (Complex.re_le_norm ⟪p,(u:UnitTorusL2)⟫_ℂ).trans
    (norm_inner_le_norm p (u:UnitTorusL2))
  refine (sub_le_sub (mul_le_mul_of_nonneg_left hi (by norm_num : (0:ℝ) ≤ 2)) hh).trans ?_
  field_simp
  rw [div_le_div_iff₀ ht hd]
  nlinarith only [sq_nonneg (δ*‖(u:UnitTorusL2)‖ - t*‖p‖)]

theorem silent {Z : Type} [MeasurableSpace Z] {V : Sample Z} {z : Z}
    (b : Bank) {r H w R : ℝ} {y : UnitTorus} (ht : 0 < t) (hδ : 0 < δ)
    (hd : 6*δ ≤ 1/4) (hH : 4 ≤ H) (hw : 0 < w)
    (h₁ : CoerciveOn a (V.A z) t (1/4) (testing w y))
    (h₂ : CoerciveOn a (V.A z) t (1/4) (testing R y)) :
    ((b.tests r).choice V a ht w R H δ).F z y = 0 := by
  refine decision_zero (by linarith only [hH]) hδ ?_ (hd.trans (h₁.rayleigh ht hw))
  apply score_upper
  intro i
  have hh := h₂.reading ht (by norm_num) ((b.list i).probe r y)
  exact hh.trans ((div_le_div_of_nonneg_right
    (pow_le_one₀ (norm_nonneg _) ((b.list i).norm_le r y)) (by norm_num)).trans
      (by linarith only [hH]))

end LocalSeed
end PhiPlane
end Critical.Shield.Prescribed
