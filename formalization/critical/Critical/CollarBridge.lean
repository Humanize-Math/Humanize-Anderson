import Critical.CollarGauge

/-! Local energy estimates in the displaced operator follow from the
cutoffs and the gap in the refreshed operator. -/
noncomputable section
namespace Critical.Collar
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 410000

variable {A B : Readout.Hamiltonian} {P R S : UnitTorusOperator}
  {t C L : ℝ} {f k : UnitTorusL2}
open LocalAverage
variable {Z : Type} [MeasurableSpace Z] (b c : Sample Z) (ω : Z)
  {K : ℝ} (r : Geometry (c.A ω) P t C K)
  (hb : r.Same (b.A ω)) (a σ x : ℝ)

def actual : Zone (pencil b ω P a σ x) P t C :=
  r.zone.change (r.zone.translated b c ω r.square r.compatible rfl hb.1 a σ x)

def referenceZone : Zone (base c ω σ) P t C :=
  r.zone.change (r.zone.scalar c ω r.square rfl σ)

include hb

theorem on_cut (v : UnitTorusDomain) :
    energy (b.A ω) t (r.zone.cut v) = energy (c.A ω) t (r.zone.cut v) := by
  rw [energy,energy,hb.1]

theorem agrees (hp : ‖P‖ ≤ 1) (ha : t*(x*a) ≤ 1)
    (hg : Positive (boost (c.A ω) t)) :
    Agreement (actual b c ω r hb a σ x) (base c ω σ) (boost (c.A ω) t) r.ext (x*a) K := by
  refine ⟨⟨hg,r.multiplier,r.support,?_⟩,?_,scalar_comm c ω t σ r.ext r.self,r.inside,r.outside⟩
  · intro z
    change diag _ (r.zone.cut z) ≤ energy _ t (r.zone.cut z) + ‖P z‖^2
    rw [boost_diag,shift_energy,on_cut b c ω r hb]
    have hn : ‖P (r.zone.cut z)‖ ≤ ‖P z‖ :=
      ((P.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hp)).trans (r.zone.bound _)
    have h := (mul_le_of_le_one_left (sq_nonneg ‖P (r.zone.cut z)‖) ha).trans
      (pow_le_pow_left₀ (norm_nonneg _) hn 2)
    linarith only [h]
  · intro z
    rw [shift_apply,base,base,LinearMap.sub_apply,LinearMap.sub_apply,hb.2]

end Critical.Collar
