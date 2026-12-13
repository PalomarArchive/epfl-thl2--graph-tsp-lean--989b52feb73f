module

public import GraphicTSP.Six.Alg
public import GraphicTSP.Six.Prize.Main

/-!
# Six: the bundled contract

`Six.spec : RepairSpec → PartitionCor → SixSpec` (Theorem 10.1): `SixPrize.six_main` gives the
parameters, the two repair algorithms with their certificates and the bounds for `sixAlg prm R₀ R₁`,
and `sixAlg_polytime` certifies its running time.
-/

@[expose] public section

namespace GraphicTSP.Six

/-- **Theorem 10.1**, from the repair theorem (Theorem 9.2) and the partition corollary
(Corollary 10.15). -/
theorem spec (hR : RepairSpec) (hP : PartitionCor) : SixSpec := by
  obtain ⟨t, σ, ht, hσ, n₀, prm, R₀, R₁, h₀, h₁, hmain⟩ := SixPrize.six_main hR hP
  exact ⟨t, σ, ht, hσ, n₀, SixPrize.sixAlg prm R₀ R₁, SixPrize.sixAlg_polytime prm h₀ h₁, hmain⟩

end GraphicTSP.Six
