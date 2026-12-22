import Critical.CollarAnnulus

/-! The inner cutoff and the complement of the exterior cutoff
are both contained in the flat portion of the displacement. -/
noncomputable section
namespace Critical.Collar.Node
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 530000

variable {A B : Readout.Hamiltonian} {P R S : UnitTorusOperator}
  {t C L : ℝ} {f k : UnitTorusL2}
variable {q : Radius} {E : Set UnitTorus} {K : ℝ} {a : ℝ}

theorem fix_cut (p : Plateau P q E) (s : Shape a) (hs : ∀ x, 8 < q x → s.θ x = 0)
    (u : UnitTorusDomain) : P (s.cut u) = (s.cut u:UnitTorusL2) := by
  apply Lp.ext
  filter_upwards [p.acts (s.cut u),s.ae u] with x hx he
  rw [hx,he]
  rcases le_or_gt (q x) 8 with h|h
  · rw [p.top x h,one_mul]
  · rw [hs x h,Complex.ofReal_zero,zero_mul,mul_zero]

theorem fix_inside (p : Plateau P q E) (s : Shape a) (hs : ∀ x, 8 < q x → s.θ x = 1)
    (u : UnitTorusDomain) : P ((u:UnitTorusL2)-s.cut u) = (u:UnitTorusL2)-s.cut u := by
  apply Lp.ext
  filter_upwards [p.acts ((u:UnitTorusL2)-s.cut u),s.remainder u] with x hx he
  rw [Submodule.coe_sub] at he
  rw [hx,he]
  rcases le_or_gt (q x) 8 with h|h
  · rw [p.top x h,one_mul]
  · rw [hs x h,Complex.ofReal_one,sub_self,zero_mul,mul_zero]

structure Flat (s : Geometry A P t C K) : Prop where
  cut : ∀ u, P (s.zone.cut u) = (s.zone.cut u:UnitTorusL2)
  inside : ∀ u : UnitTorusDomain, P ((u:UnitTorusL2)-s.ext u) = (u:UnitTorusL2)-s.ext u

open Profile
variable {Z : Type} [MeasurableSpace Z]
theorem flat_annulus :
    ∃ B : ℝ, 0 < B ∧ ∀ {w r R D : ℝ}, 0 < w → B*w ≤ r → r ≤ 1 →
      2*Real.pi*R < r → 0 ≤ D →
      ∀ (b b' c : Sample Z) (ω : Z) (z : UnitTorus)
        {P : UnitTorusOperator} {E : Set UnitTorus},
      Plateau P (radius z r) E → ‖P‖ ≤ 1 →
      ∀ {G : KineticMatrix} (hG : matrixCube G (1/8)),
      c.ref.D = (matrixKinetic G hG).D → Decay.Prepared (c.V ω) w D →
      speed w (c.A ω) → Positive (boost (c.A ω) (w^2)) →
      Exterior (b.A ω) (c.A ω) z R → Exterior (b'.A ω) (c.A ω) z R →
      ∃ s : Geometry (c.A ω) P (w^2) (loss D+3) (Real.sqrt (1+2*loss D)),
        s.Same (b.A ω) ∧ s.Same (b'.A ω) ∧ Flat s := by
  obtain ⟨B,hB,h⟩ := layouts
  refine ⟨B,hB,?_⟩
  intro w r R D hw hr hu hs hd b b' c ω z P E p hp G hG he hv hf hg ha ha'
  obtain ⟨hq,k,hk,hc,⟨s⟩⟩ := h hw hr z
  have ht := (mul_pos hB hw).trans_le hr
  have hD : 0 ≤ loss D := by unfold loss; positivity
  have hm := allowance c ω hG he hw hv hd hk hc
  exact ⟨s.geometry p hp hD (c.symmetric ω) (hf _ hq) hm hg,
    s.same p hp hD (c.symmetric ω) (hf _ hq) hm hg (ha.high ht hu hs),
    s.same p hp hD (c.symmetric ω) (hf _ hq) hm hg (ha'.high ht hu hs),
    fix_cut p s.θ (fun x hx => s.outer x (by linarith)),
    fix_inside p s.χ (fun x hx => s.switch.2 x (by linarith))⟩

end Critical.Collar.Node
