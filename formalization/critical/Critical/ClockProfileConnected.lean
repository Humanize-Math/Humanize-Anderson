import Critical.ClockProfileCharge

/-! Only the three connected contractions have to be estimated along each arc. -/
noncomputable section
namespace Critical.TwoLoop.Physical
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open scoped FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 550000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    {β : ℝ} {s : Setup β} {m : Method s} {valid : Course Z m → Prop}
    {v : Visit μ valid} (r : v.Retained) (j : ℕ)




variable {r j} {G : KineticMatrix} {i C D N K δ l u ω a d : ℝ}




open Return.Difference


variable {t : ℝ}


variable {c b E : ℝ}



variable {m S u₀ j₀ : ℝ}

structure Connected (i C b z E j₀ m u₀ : ℝ) : Prop where
  third : |j₀ - (16*i+b*Profile.third i z)| ≤ C*E
  mass : |m - (-i + b*integratedAlpha i z)| ≤ C*E
  joined : |u₀ - b*Profile.joined i z| ≤ C*E

theorem connected_fit (hc : 1000000 ≤ c) (hn : N = c^16)
    (h : Profile.Control i D N K) (hi : i ≤ 1) (hu : 1 ≤ C)
    (hr : C*Profile.allowance i C ≤ D) (hw : 0 < ω) (hu' : ω ≤ 1) (hl : l ≤ t) (hx : t ≤ u)
    (ha : v.p.a.ω = matrixSymbol G) (hg : 0 < Real.sqrt G.det)
    (hG : matrixCube G (1/8)) (hs : ∀ i j, G i j = G j i)
    (ht : radiusTime t ≤ 1/c^48)
    (he : ∀ k, M r j (-k) t = M r j k t)
    (hh : ∀ i l, |M r j 0 t - M r j (direction i l) t| ≤ 1/c^12)
    (hs' : |T r j G t| ≤ 4*(1/c^12))
    (hb : 0 < B r j G t) (hb' : B r j G t ≤ C/N) (hi' : 1/B r j G t ≤ C*N)
    (hm : Connected i C (B r j G t) (T r j G t/B r j G t)
      (Profile.price (B r j G t) ω l u t) (J r j G t) (α r j G t) (U r j G t)) :
    Profile.Fits i C (B r j G t) (T r j G t/B r j G t)
      (Profile.price (B r j G t) ω l u t) (J r j G t) (α r j G t) (U r j G t)
      (P r j G t) := by
  refine ⟨hm.third,hm.mass,hm.joined,?_⟩
  have h₀ : 1 ≤ c := by linarith only [hc]
  have hp := zero_lt_one.trans_le h₀
  have hC := control_power h hu hr h₀ hn
  obtain ⟨h₁,h₂⟩ := power_ranges h₀ hn hC hb' hi'
  obtain ⟨h₃,h₄⟩ := price_sandwich h₀ hb h₁ h₂ hw hu' hl hx
  rw [← mul_div_assoc,mul_one] at hs'
  obtain ⟨h₅,h₆,h₇⟩ := first_product_control hc hb h₁ h.positive hi hC hu h₄ hs' hm.mass
  have h₈ : 6/c^12 ≤ 1 :=
    (div_le_one (by positivity)).mpr ((show (6:ℝ) ≤ c by linarith only [hc]).trans
      (le_self_pow₀ h₀ (by decide)))
  have ht' : radiusTime t ≤ 1/2 := ht.trans
    (one_div_le_one_div_of_le (by norm_num) ((show (2:ℝ) ≤ c by linarith only [hc]).trans
      (le_self_pow₀ h₀ (by decide))))
  have h₉ := h₆.trans h₈
  rw [← amplitude_eq ha hb] at h₉
  have h₁₀ := predict ha hg hG hs ht' h₉ he
    (fun i l => (hh i l).trans ((div_le_one (by positivity)).mpr (one_le_pow₀ h₀)))
  rw [amplitude_eq ha hb] at h₁₀
  exact charge_binary hc hu h₃ hb h₂ (Mass.pos t) ht h₅ h₇ h₁₀

end Critical.TwoLoop.Physical
