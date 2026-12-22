import PaperAlignment.TalentiBudget

/-! Linear changes of variables for the weak four-dimensional Sobolev estimate. -/
noncomputable section
namespace Critical.Modes.Anisotropic
open PAM4D FixedMass MeasureTheory Matrix TwoLoop.Quadrature
open scoped Matrix ENNReal
set_option maxHeartbeats 950000


variable {B G : KineticMatrix}


variable {u : X → ℝ} {du : Fin 4 → X → ℝ}



open Critical.Shield.Prescribed


variable {h : X → ℝ} {a κ ν x t : ℝ}

theorem coercivity (hg : matrixCube G (1/8)) (hs : ∀ i j, G i j = G j i)
    (hu : MemLp u 2 volume) (hd : ∀ i, MemLp (du i) 2 volume)
    (hw : hasWeakGradient4 u du) (hh : MemLp h 2 volume) (ha : 0 ≤ a)
    (hk : κ ≤ 1) (hm : Real.sqrt (∫ x, (h x)^2) ≤ (1-κ)*sharpConstant G) :
    κ * energy G du + a ≤ energy G du + a - (∫ x, h x * (u x)^2) ∧
      κ * (energy G du + a) ≤ energy G du + a - (∫ x, h x * (u x)^2) := by
  obtain ⟨hl,he⟩ := sharp_sobolev hg hs hu hd hw
  exact FixedMass.profile_form_coercivity hk (Real.sqrt_nonneg _) ha hm
    (FixedMass.potential_pairing_abs_le hh hl) he

theorem profile_coercivity (hg : matrixCube G (1/8)) (hs : ∀ i j, G i j = G j i)
    (ht : t < 1+x) (hn : ν ≤ 1)
    (hu : MemLp u 2 volume) (hd : ∀ i, MemLp (du i) 2 volume)
    (hw : hasWeakGradient4 u du) (hh : MemLp h 2 volume) (ha : 0 ≤ a)
    (hm : (∫ y, (h y)^2) ≤ 2*budget G ν x t*leading G x t) :
    let k := 1-Real.sqrt (1-ν)
    k * energy G du + a ≤ energy G du + a - (∫ y, h y * (u y)^2) ∧
      k * (energy G du + a) ≤ energy G du + a - (∫ y, h y * (u y)^2) := by
  have hb : (Real.sqrt (∫ y, (h y)^2))^2 = ∫ y, (h y)^2 :=
    Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))
  apply coercivity hg hs hu hd hw hh ha (sub_le_self _ (Real.sqrt_nonneg _))
  rw [sub_sub_cancel]
  exact budget_small (kinetic_det_pos hg hs) ht hn (hb.trans_le hm)

end Critical.Modes.Anisotropic
