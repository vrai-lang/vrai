import Surface.Syntax

namespace LegacyFix.TypeAlias

abbrev SExpr := Surface.Expr

def pair (x : SExpr) : Option (SExpr × SExpr) := some (x, x)

def triple (x : Surface.Expr) : List Surface.Expr := [x, x, x]

end LegacyFix.TypeAlias
